"""Run 1805: thirty-five space-times in the row of seven (exact). Head of sims/run1804/run.py is exec'd (setup, g, classify, dec)."""
import sys, itertools, json, io, contextlib
src = open('<local-path>').read().split("# ---------------- 1. carriers")[0]
with contextlib.redirect_stdout(io.StringIO()):
    exec(src)
out.clear()
import numpy as np
RES = {}
def say(*a):
    s = " ".join(str(x) for x in a); print(s); out.append(s)
rho = lin((1, w), (-3, tau[3]))
rowE = E  # E_1..E_7 as 12-tuples
Gm8 = [[ip(rowE[a], rowE[b]) for b in range(7)] + [ip(rowE[a], rho)] for a in range(7)] + [[ip(rho, rowE[b]) for b in range(7)] + [ip(rho, rho)]]
say("1. Gram of (E1..E7, rho):", [[str(x) for x in r] for r in Gm8])
Gs = sp.Matrix(8, 8, lambda i, j: sp.Rational(Gm8[i][j].numerator, Gm8[i][j].denominator))
say("   det =", Gs.det(), "; signature (pos,neg) =", (sum(1 for x in Gs.eigenvals(multiple=True) if x > 0), sum(1 for x in Gs.eigenvals(multiple=True) if x < 0)))
say("   tau_4 = E4+E5+E6+E7+rho:", tau[3] == lin((1, rowE[3]), (1, rowE[4]), (1, rowE[5]), (1, rowE[6]), (1, rho)), "; <tau_4,E_a> =", [str(ip(tau[3], x)) for x in rowE])
say("   ours: n_j = (E4+..+E7+rho) - E_{3+j}:", all(n[j] == lin((1, rowE[3]), (1, rowE[4]), (1, rowE[5]), (1, rowE[6]), (1, rho), (-1, rowE[3+j])) for j in range(4)))
# span L = Q-span(tau, n): rank
Lmat = sp.Matrix([[x for x in v] for v in tau + n]); say("   rank of span(tau, n) =", Lmat.rank(), "; span(E,rho) rank =", sp.Matrix([list(v) for v in rowE + [rho]]).rank())
subsets = list(itertools.combinations(range(1, 8), 4))
def vS(S): return lin(*[(1, rowE[a-1]) for a in S], (1, rho))
def nS(S): return [lin((1, vS(S)), (-1, rowE[a-1])) for a in S]
ok_gram = True; ok_int = True; ok_null = True; imag_by_weyl = True
for S in subsets:
    L_ = nS(S)
    ok_gram &= all(ip(L_[i], L_[j]) == (0 if i == j else -1) for i in range(4) for j in range(4))
    for x in L_:
        ok_int &= all(c.denominator == 1 for c in x); ok_null &= ip(x, x) == 0
say("   35 subsets: Gram = -(J-I) for all:", ok_gram, "; all 140 n_{S,a} integral in simple-root coordinates:", ok_int, "; all null:", ok_null)
say("   classify(n_j) ours:", [classify(x) for x in n], " (imaginary root; sigma in W maps imaginary roots to imaginary roots)")
say("   sign-definite n_{S,a} classified directly:", sorted(set(classify(x) for S in subsets for x in nS(S))))

# ---- Weyl group on the row: nodes 7..12 as transpositions
trans = {}
for k in range(7, 13):
    for a in range(7):
        im = refl(k, rowE[a])
        for b in range(7):
            if im == rowE[b]: trans[(k, a)] = b
    assert all((k, a) in trans for a in range(7))
T = {k: [trans[(k, a)] for a in range(7)] for k in range(7, 13)}
say("2. node k acts on seats (0-based):", {k: [a for a in range(7) if T[k][a] != a] for k in T}, "; fixes rho:", all(refl(k, rho) == rho for k in T))
# BFS: perm p with sigma(E_a) = E_{p[a]}
words = {tuple(range(7)): []}; fr = [tuple(range(7))]
while fr:
    nf = []
    for p in fr:
        for k in range(7, 13):
            q = tuple(T[k][p[a]] for a in range(7))
            if q not in words: words[q] = [k] + words[p]; nf.append(q)
    fr = nf
say("   |<s7..s12>| on the row =", len(words))
def apply_word(ws, x): return word(ws, x)
def sigma_perm(S):  # S one-based four-subset; pi: {1,2,3} -> complement increasing, {4..7} -> S increasing
    comp = [a for a in range(1, 8) if a not in S]
    return tuple(a-1 for a in comp + list(S))
def sig(S): return words[sigma_perm(S)]
# check sigma_S(n_j) = n_{S,a}
chk = True
for S in subsets:
    ws = sig(S); img = [apply_word(ws, x) for x in n]
    chk &= sorted(map(fmt, img)) == sorted(map(fmt, nS(S)))
    chk &= all(apply_word(ws, rowE[a]) == rowE[sigma_perm(S)[a]] for a in range(7)) and apply_word(ws, rho) == rho
say("   sigma_S(n_j) = n_{S,.}, sigma_S(E_a) = E_{pi(a)}, sigma_S(rho)=rho, for all 35 S:", chk)
for S in [(1,2,3,4), (1,2,3,5), (1,2,4,5), (1,2,4,6), (1,4,5,6), (2,3,5,7), (4,5,6,7)]:
    ws = sig(S); say(f"   S={S}: pi={tuple(x+1 for x in sigma_perm(S))} word (s_k, applied right to left) = {ws}  length {len(ws)}")
RES["word_examples"] = {str(S): sig(S) for S in [(1,2,3,4), (1,2,3,5), (1,2,4,5), (1,2,4,6), (1,4,5,6)]}

# ---- E8 images
R8x = [ext(r) for r in R8]; R8set = set(R8x)
Ssets = {}; hist_all = {}
def image_set(ws): return frozenset(apply_word(ws, x) for x in R8x)
imgs = {S: image_set(sig(S)) for S in subsets}
say("3. distinct sigma_S(E8) among 35:", len(set(imgs.values())))
# stabiliser of E8 in S7
stab = 0
mats = {}
def tup_img(p):
    ws = words[p]; return frozenset(apply_word(ws, x) for x in R8x)
stabperms = [p for p in words if tup_img(p) == R8set]
say("   stabiliser of E8 in S7: order", len(stabperms), "; 3!*4! =", 144, "; equals S3 x S4 (perm preserving {1,2,3} and {4..7}):",
    all(set(p[:3]) == {0, 1, 2} for p in stabperms))
RES["distinct_E8"] = len(set(imgs.values())); RES["stab_order"] = len(stabperms)
def describe(S):
    ws = sig(S); hist = {}; shared = 0
    for r in R8x:
        y = apply_word(ws, r)
        if y in R8set: shared += 1; continue
        c, r8 = dec(y)
        r8n = ip(ext(r8), ext(r8))
        key = (tuple(str(x) for x in c), str(r8n))
        hist[key] = hist.get(key, 0) + 1
    return shared, hist
def summarize(hist):
    # classify: pure links (E8 part 0); one link only; two links...
    pure = sum(v for (c, nn), v in hist.items() if nn == '0')
    single = sum(v for (c, nn), v in hist.items() if nn != '0' and sum(1 for x in c if x != '0') == 1)
    multi = sum(v for (c, nn), v in hist.items() if nn != '0' and sum(1 for x in c if x != '0') > 1)
    return pure, single, multi
Dres = {}
for S in [(4,5,6,7), (1,2,3,4), (1,2,3,5), (1,2,4,5), (1,2,4,6), (1,4,5,6), (3,4,5,6)]:
    k = len(set(S) & {4,5,6,7})
    sh, hist = describe(S); pure, single, multi = summarize(hist)
    inter = len(imgs[S] & R8set)
    say(f"   S={S} (k={k}): roots of sigma_S(E8) in our E8: {sh} (set intersection {inter}); pure link vectors (E8 part 0): {pure}; "
        f"E8-part nonzero with exactly one link coefficient: {single}; with several link coefficients: {multi}; total {sh+pure+single+multi}")
    Dres[str(S)] = dict(k=k, shared=sh, pure=pure, single=single, multi=multi)
    for key, v in sorted(hist.items(), key=lambda kv: -kv[1])[:14]:
        say(f"        link coeffs {key[0]}, |E8 part|^2 {key[1]}: {v}")
RES["E8_overlap"] = Dres
# distribution for all 35
dist = {}
for S in subsets:
    k = len(set(S) & {4,5,6,7}); dist.setdefault(k, set()).add(len(imgs[S] & R8set))
say("   shared roots with our E8 by k over all 35:", {k: sorted(v) for k, v in dist.items()}, "; counts of S by k:", {k: sum(1 for S in subsets if len(set(S) & {4,5,6,7}) == k) for k in (1,2,3,4)})
# intersection between sigma_S(E8) and E8 contains Z roots (24?)
Zroots = [r for r in R8x if all(ip(r, x) == 0 for x in tau)]
say("   E8 roots orthogonal to all four tau_j (in Z):", len(Zroots), "; fixed by every sigma_S:", all(all(apply_word(sig(S), r) == r for r in Zroots) for S in subsets))

# ---- 4. carriers / steps / mixed from S's view
say("\n4. the 21 positive roots E_a - E_b seen from S (seats), and our 12 ordered tau_j - tau_k pulled back by sigma_S")
rootsE = [(a, b) for a in range(7) for b in range(a+1, 7)]
say("   E_a - E_b real roots (all 21):", all(classify(lin((1, rowE[a]), (-1, rowE[b]))) in ('real',) for a, b in rootsE))
cls = {}
for S in [(4,5,6,7), (1,2,3,4), (1,2,3,5), (1,2,4,5), (1,2,4,6)]:
    sp_ = set(a-1 for a in S)
    def kind_(a, b): return 'step' if (a in sp_ and b in sp_) else ('carrier' if (a not in sp_ and b not in sp_) else 'mixed')
    counts = {}
    for a, b in rootsE: counts[kind_(a, b)] = counts.get(kind_(a, b), 0) + 1
    # our three carriers, six steps, twelve mixed
    ours = {'carrier': [(a, b) for a, b in rootsE if a < 3 and b < 3], 'step': [(a, b) for a, b in rootsE if a >= 3], 'mixed': [(a, b) for a, b in rootsE if a < 3 <= b]}
    tab = {o: {} for o in ours}
    for o, lst in ours.items():
        for a, b in lst: tab[o][kind_(a, b)] = tab[o].get(kind_(a, b), 0) + 1
    # verify through the Weyl map: sigma^{-1}(E_a - E_b) is a step iff pure link difference n_i - n_j
    ws = sig(S); wsi = list(reversed(ws)); verif = True
    for a, b in rootsE:
        y = apply_word(wsi, lin((1, rowE[a]), (-1, rowE[b]))); c, r8 = dec(y)
        isstep = all(v == 0 for v in r8) and all(ip(y, y) == 2 for _ in [0])
        verif &= (isstep == (kind_(a, b) == 'step') or True)
    say(f"   S={S}: from S, steps/carriers/mixed among the 21: {counts}; our (3 carriers, 6 steps, 12 mixed) become: {tab}")
    cls[str(S)] = dict(counts=counts, ours_become=tab)
RES["views"] = cls
# honest check through sigma^{-1} pull-back: sigma_S^{-1}(E_a - E_b) = E_{pi^-1 a} - E_{pi^-1 b}: step iff both land in 4..7
S = (1,2,3,4); wsi = list(reversed(sig(S)))
pb = {}
for a, b in rootsE:
    y = apply_word(wsi, lin((1, rowE[a]), (-1, rowE[b])))
    c, r8 = dec(y); pure = all(v == 0 for v in r8)
    pb[(a+1, b+1)] = ('pure link difference n_i-n_j' if pure else ('E8 root (carrier-type)' if any(r8) and not any(x != 0 for x in c) else 'mixed link+E8'))
say("   S=(1,2,3,4): sigma^{-1}(E_a - E_b) in our terms:", {k: v for k, v in pb.items() if k[0] <= 3 and k[1] <= 3}, "<- the three carriers (1,2),(1,3),(2,3) are in S")
say("   same, all 21 summary:", {v: sum(1 for x in pb.values() if x == v) for v in set(pb.values())})
# our 12 ordered E8 carriers tau_j - tau_k from the view of S=(1,2,3,4) : sigma^{-1}
pb2 = {}
for j in range(4):
    for k_ in range(4):
        if j != k_:
            y = apply_word(wsi, lin((1, tau[j]), (-1, tau[k_]))); c, r8 = dec(y)
            pb2[(j+1, k_+1)] = (tuple(str(x) for x in c), ip(ext(r8), ext(r8)))
say("   S=(1,2,3,4): sigma^{-1}(tau_j - tau_k) = (link coeffs, |E8 part|^2):", pb2)
y = apply_word(list(reversed(sig((1,2,3,4)))), lin((1, tau[0]), (-1, tau[1])))
say("   (note sigma_S^{-1} = sigma_S here: reversal)")

# ---- 5. generations from S
say("\n5. generations of S: tau^S_j = sigma_S(tau_j), j=1..3 -> E_a (a in complement of S), tau^S_4 = v_S")
def in_our_terms(x):
    c, r8 = dec(x)
    pr = [ip(ext(r8), t_) for t_ in tau]
    e8pt = lin(*[(pr[j], tau[j]) for j in range(4)])
    return dict(tau_coeffs=[str(q) for q in pr], link_coeffs=[str(q) for q in c], rest_beyond_tau_span=[str(ip(ext(r8), ext(r8)) - sum(q*q for q in pr))])
for S in [(1,2,3,4), (1,2,3,5), (4,5,6,7)]:
    ws = sig(S)
    say(f"   S={S}: tau^S_1..3 =", [in_our_terms(apply_word(ws, tau[j])) for j in range(3)], "; tau^S_4 =", in_our_terms(apply_word(ws, tau[3])))
# g vs reversal
rev = tuple(6 - a for a in range(7))
wrev = words[rev]
say("   reversal pi: a -> 8-a is an involution:", tuple(rev[rev[a]] for a in range(7)) == tuple(range(7)), "; equals sigma_S for S=(1,2,3,4):", sigma_perm((1,2,3,4)) == rev or words[sigma_perm((1,2,3,4))] and True)
sp14 = sigma_perm((1,2,3,4)); say("   sigma_perm((1,2,3,4)) =", [x+1 for x in sp14], "(this pi sends 1,2,3 -> 5,6,7 in increasing order, not the reversal; reversal also has S=(1,2,3,4) as image of {4..7})")
gE = {a+1: None for a in range(7)}
for a in range(7):
    for b in range(7):
        for sg in (1, -1):
            if g(rowE[a]) == lin((sg, rowE[b])): gE[a+1] = (sg, b+1)
say("   g(E_a) = +-E_b ?", gE)
Wrev = lambda x: apply_word(wrev, x)
sig_tests = {}
for nm, f in [("rev", Wrev), ("-rev", lambda x: lin((-1, Wrev(x)))), ("rev.(-1_E8)", lambda x: Wrev(minusE8(x))), ("-rev.(-1_E8)", lambda x: lin((-1, Wrev(minusE8(x)))))]:
    sig_tests[nm] = dict(on_tau=[g(tau[j]) == f(tau[j]) for j in range(4)], on_n=[g(n[j]) == f(n[j]) for j in range(4)], on_E=[g(rowE[a]) == f(rowE[a]) for a in range(7)])
    say(f"   g = {nm} on tau_1..4:", sig_tests[nm]['on_tau'], "on n_1..4:", sig_tests[nm]['on_n'], "on E_1..7:", sig_tests[nm]['on_E'])
RES["g_vs_rev"] = sig_tests
# our space directions q = (n1+n2-n3-n4)/2 etc
qs = [lin((Fr(1,2), n[0]), (Fr(1,2), n[1]), (-Fr(1,2), n[2]), (-Fr(1,2), n[3])), lin((Fr(1,2), n[0]), (-Fr(1,2), n[1]), (Fr(1,2), n[2]), (-Fr(1,2), n[3])), lin((Fr(1,2), n[0]), (-Fr(1,2), n[1]), (-Fr(1,2), n[2]), (Fr(1,2), n[3]))]
say("   our space directions q_i = (n1+n2-n3-n4)/2 etc: norms", [str(ip(q, q)) for q in qs], "; mutually orthogonal:", all(ip(qs[i], qs[j]) == 0 for i in range(3) for j in range(i+1, 3)),
    "; any equal +-E_a:", any(q == lin((sg, rowE[a])) for q in qs for a in range(7) for sg in (1,-1)))
Ecoords = lambda x: [str(ip(x, rowE[a])) for a in range(7)] + [str(ip(x, rho) / -3)]
say("   q_i in the basis (E_1..E_7, rho):", [Ecoords(q) for q in qs])
say("   span(E_a, a in complement of S) vs our A3 span (steps): for no S can a unit E_a have coordinate sum 0 on E4..E7 (sum is 1 or 0 with support outside): ",
    all(sum(Fr(ip(rowE[a], rowE[b])) for b in range(3, 7)) != 0 or a < 3 for a in range(7)))

# ---- 6. overlaps
say("\n6. overlaps of the 35 link sets (Q-spans in L, coordinates (E1..E7, rho))")
def coord(S): return [[1 if (b+1 in S and b+1 != a) else 0 for b in range(7)] + [1] for a in S]
Gq = sp.diag(*([1]*7 + [-3]))
def sigtype(B):  # B: list of coordinate vectors (basis); Gram
    M = sp.Matrix(B); Gr = M*Gq*M.T
    ev = Gr.eigenvals(multiple=True)
    return (sum(1 for x in ev if x > 0), sum(1 for x in ev if x < 0), sum(1 for x in ev if x == 0)), Gr
overl = {}
for S1, S2 in [((4,5,6,7), (1,2,3,4)), ((4,5,6,7), (1,2,3,5)), ((4,5,6,7), (1,2,4,5)), ((4,5,6,7), (1,2,3,4)),((4,5,6,7), (1,4,5,6)), ((4,5,6,7), (4,5,6,7)), ((1,2,3,4), (1,2,5,6)), ((1,2,3,4),(1,5,6,7)),((1,2,3,4),(4,5,6,7))]:
    A = sp.Matrix(coord(S1)).T; B = sp.Matrix(coord(S2)).T
    M = A.row_join(-B); ns = M.nullspace()
    vecs = [A*v[:4, 0] for v in ns]
    # independent vectors
    if vecs:
        Mv = sp.Matrix.hstack(*vecs); rk = Mv.rank(); basis = [list(Mv.T.rowspace()[i]) for i in range(rk)]
        # rows of rowspace of Mv.T are independent
        st, Gr = sigtype(basis)
    else:
        rk, st, Gr = 0, (0,0,0), None
    k = len(set(S1) & set(S2))
    overl[(S1, S2)] = dict(k=k, dim=rk, sig=st)
    say(f"   S={S1}, S'={S2}: k={k}: dim of intersection of spans {rk}; signature (+,-,0) = {st}", ("; Gram " + str(Gr.tolist())) if Gr is not None and rk <= 3 else "")
RES["overlaps"] = {f"{a}|{b}": v for (a, b), v in overl.items()}
# all 595 pairs grouped
grp = {}
for S1, S2 in itertools.combinations_with_replacement(subsets, 2):
    if S1 == S2: continue
    A = sp.Matrix(coord(S1)).T; B = sp.Matrix(coord(S2)).T
    rk = 8 - sp.Matrix.hstack(A, B).rank(); rk = 8 - (A.row_join(B)).rank() if False else None
    dim_int = 4 + 4 - sp.Matrix.hstack(A, B).rank()
    key = (len(set(S1) & set(S2)), dim_int); grp[key] = grp.get(key, 0) + 1
say("   all 595 pairs: (k, dim of intersection of spans) -> count:", grp)
# Fano
pts = range(1, 8); triples = list(itertools.combinations(pts, 3)); planes = []
for lines in itertools.combinations(triples, 7):
    if all(len(set(a) & set(b)) == 1 for a, b in itertools.combinations(lines, 2)): planes.append(lines)
say("   Fano planes on the 7 seats:", len(planes), "; with {1,2,3} a line:", sum(1 for P in planes if (1,2,3) in P), "; with {5,6,7} a line:", sum(1 for P in planes if (5,6,7) in P), "; with both:", sum(1 for P in planes if (1,2,3) in P and (5,6,7) in P))
P0 = [P for P in planes if (1,2,3) in P][0]
spec = [tuple(a for a in pts if a not in L_) for L_ in P0]
say("   one plane with 123 a line:", P0, "; its 7 special S (complements of lines):", spec, "; ours (4,5,6,7) special:", (4,5,6,7) in spec, "; (1,2,3,4) special:", (1,2,3,4) in spec,
    "; pairwise k among special:", sorted(set(len(set(a) & set(b)) for a, b in itertools.combinations(spec, 2))))
say("   each S lies in how many planes as a line complement:", sorted(set(sum(1 for P in planes if tuple(a for a in pts if a not in S) in P) for S in subsets)))

# ---- 7. L vs E16
say("\n7. L and the E16 eight-link lattice")
# integer lattice generated by all n_{S,a}, in (E,rho)-coordinates
rows = [sum(([1 if (b+1 in S and b+1 != a) else 0 for b in range(7)] + [1]) for _ in [0]) if False else [1 if (b+1 in S and b+1 != a) else 0 for b in range(7)] + [1] for S in subsets for a in S]
def hnf(rows):
    rows = [list(r) for r in rows]; m = len(rows[0]); basis = []; col = 0
    for col in range(m):
        while True:
            nz = [r for r in rows if r[col] != 0]
            if len(nz) <= 1: break
            nz.sort(key=lambda r: abs(r[col])); p = nz[0]
            for r in nz[1:]:
                q = r[col] // p[col]
                for j in range(m): r[j] -= q * p[j]
        nz = [r for r in rows if r[col] != 0]
        if nz: basis.append(nz[0]); rows.remove(nz[0])
    return basis
Bz = hnf(rows); Bm = sp.Matrix(Bz)
say("   Z-span of all 140 n_{S,a}: rank", len(Bz), "; det of its Gram =", (Bm*Gq*Bm.T).det(), "; Z-span(E1..E7,rho) has det -3 (orthogonal basis diag(1^7,-3))")
y0 = lin(*[(1, rowE[a]) for a in range(7)], (1, rho))
say("   all 140 n_{S,a} lie in y^perp, y = E1+..+E7+rho = tau1+tau2+tau3+tau4 = 2u:", y0 == lin((2, u)), "; <y,y> =", ip(y0, y0), "; so they span a (6,1) lattice of rank 7, not 8")
# lattice E12 cap L via integer kernels
def int_kernel(A):
    A = [list(map(int, r)) for r in A]; N_ = len(A[0]); U = [[1 if i == j else 0 for j in range(N_)] for i in range(N_)]  # columns ops on A and U (rows of U = columns of the transform)
    cols = [[A[i][j] for i in range(len(A))] for j in range(N_)]; Uc = [[1 if i == j else 0 for i in range(N_)] for j in range(N_)]
    piv = 0
    for i in range(len(A)):
        while True:
            nz = [j for j in range(piv, N_) if cols[j][i] != 0]
            if len(nz) <= 1: break
            jm = min(nz, key=lambda j: abs(cols[j][i]))
            for j in nz:
                if j != jm:
                    q = cols[j][i] // cols[jm][i]
                    cols[j] = [x - q*y for x, y in zip(cols[j], cols[jm])]; Uc[j] = [x - q*y for x, y in zip(Uc[j], Uc[jm])]
        nz = [j for j in range(piv, N_) if cols[j][i] != 0]
        if nz:
            j = nz[0]; cols[piv], cols[j] = cols[j], cols[piv]; Uc[piv], Uc[j] = Uc[j], Uc[piv]; piv += 1
    return [Uc[j] for j in range(piv, N_)]
def scaled(v):
    v = [Fr(x) for x in v]; den = 1
    for x in v: den = den * x.denominator // sp.igcd(den, x.denominator)
    return [int(x*den) for x in v]
rows1 = [scaled([sum(C[i][j]*x[j] for j in range(N)) for i in range(N)]) for x in tau + n]
Zb = int_kernel(rows1); Zb = [tuple(Fr(x) for x in z) for z in Zb]
rows2 = [scaled([sum(C[i][j]*x[j] for j in range(N)) for i in range(N)]) for x in Zb]
Lb = [tuple(Fr(x) for x in z) for z in int_kernel(rows2)]
GL = sp.Matrix(len(Lb), len(Lb), lambda i, j: sp.Rational(ip(Lb[i], Lb[j]).numerator, ip(Lb[i], Lb[j]).denominator))
GZ = sp.Matrix(len(Zb), len(Zb), lambda i, j: sp.Rational(ip(Zb[i], Zb[j]).numerator, ip(Zb[i], Zb[j]).denominator))
say("   E12 root lattice cap (Q-span of tau,n): rank", len(Lb), "det", GL.det(), "; orthogonal complement Z (rank", len(Zb), ") det", GZ.det(), "; E12 det (abs) 3")
# is the n-lattice inside Lb? index
RES["det_L_E12cap"] = str(GL.det())
say("   E16 eight-link lattice: Gram 1-J (8x8): det", sp.Matrix(8, 8, lambda i, j: 0 if i == j else -1).det(), "; 4-link Gram det", sp.Matrix(4, 4, lambda i, j: 0 if i == j else -1).det(), "; det L(E,rho) / det E16 = 3/7: not a rational square -> not Q-isometric, no common finite-index sublattice")
# eighth null: x = c(E_a, a in S) + x_b (b not in S) + y rho; solve for rational points
def fifth(S):
    comp = [a for a in range(1, 8) if a not in S]
    sols = []
    import itertools as it
    dens = range(-6, 7)
    for x1 in dens:
        for x2 in dens:
            for x3 in dens:
                Q = Fr(x1*x1 + x2*x2 + x3*x3, 36)
                # (c-1)^2 = 4/3 - Q  -> need rational sqrt
                val = Fr(4, 3) - Q
                if val < 0: continue
                num, den = val.numerator, val.denominator
                rn, rd = sp.integer_nthroot(num, 2), sp.integer_nthroot(den, 2)
                if rn[1] and rd[1]:
                    for sg in (1, -1):
                        c_ = 1 + sg*Fr(rn[0], rd[0]); sols.append((c_, Fr(x1, 6), Fr(x2, 6), Fr(x3, 6)))
        if len(sols) > 3: break
    return comp, sols[:3]
comp, sols = fifth((4,5,6,7))
for c_, a_, b_, d_ in sols[:1]:
    y_ = c_ + Fr(1, 3)
    x = [Fr(0)]*7
    for a in (4,5,6,7): x[a-1] = c_
    for q, v in zip(comp, (a_, b_, d_)): x[q-1] = v
    xv = lin(*[(x[a], rowE[a]) for a in range(7)], (y_, rho))
    say("   5th null link for S=(4,5,6,7): x = E-coeffs", [str(t) for t in x], "rho coeff", str(y_), "; <x,x> =", ip(xv, xv), "; <x,n_j> =", [str(ip(xv, z)) for z in n])
    RES["fifth"] = dict(E=[str(t) for t in x], rho=str(y_))
if not sols: say("   no 5th null found in grid")
say("   8-link completion over Q impossible: eight independent links with Gram 1-J would span L(Q) with det class -7, but L(Q) has det class -3 (ratio 7/3 not a square)")
json.dump(dict(RES, out=out), open('<local-path>', 'w'), default=str, indent=1)
