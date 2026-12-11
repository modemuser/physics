"""Run 1801 part 3: family cycle, left multiplications, cosets, units, E16 links. Needs compat.pkl from run2.py."""
import sys, pickle, json, io, contextlib
sys.path.insert(0, '<local-path>')
with contextlib.redirect_stdout(io.StringIO()):
    import run as P1
from run import *
import numpy as np
from fractions import Fraction as Fr
from collections import Counter
D = pickle.load(open('<local-path>', 'rb'))
compat, inV, GRP = D['compat'], D['inV'], D['GRP']
Vset = set(inV)
res = {}
def say(*a, end="\n"): print(*a, end=end, flush=True)

# spine quaternions (as given)
u = lin(*[(Fr(1, 2), tau[j]) for j in tau]); t = {j: lin((1, tau[j]), (Fr(-1, 2), u)) for j in tau}
basis = [u, lin((1, t[1]), (1, t[2])), lin((1, t[1]), (1, t[3])), lin((1, t[1]), (1, t[4]))]
Q = {i: tuple(ip8(R[i], b) for b in basis) for i in inV}
Qinv = {q: i for i, q in Q.items()}
def hamilton(x, y):
    a1, b1, c1, d1 = x; a2, b2, c2, d2 = y
    return (a1*a2 - b1*b2 - c1*c2 - d1*d2, a1*b2 + b1*a2 + c1*d2 - d1*c2, a1*c2 - b1*d2 + c1*a2 + d1*b2, a1*d2 + b1*c2 - c1*b2 + d1*a2)
def qinv(x):
    n = sum(c * c for c in x); return (x[0] / n, -x[1] / n, -x[2] / n, -x[3] / n)
tq4 = tuple(ip8(tau[4], b) for b in basis); tq = {j: tuple(ip8(tau[j], b) for b in basis) for j in tau}
say("tau_4 as a quaternion:", tuple(str(x) for x in tq4))

# family cycle F: element of the S4 = <reflections in tau_j - tau_k> acting as conjugation by tau_4 on V
def vec_idx(v): return IDX[tuple(int(x) for x in v)]
def refl_perm_root(i): return np.array([IDX[tuple(int(x) for x in e8.mirror_root(R[i], R[a]))] for a in range(N)])
d12 = vec_idx(lin((1, tau[1]), (-1, tau[2]))); d23 = vec_idx(lin((1, tau[2]), (-1, tau[3])))
F1 = refl_perm_root(d12)[refl_perm_root(d23)]   # first d23 then d12
F2 = np.argsort(F1)
def spine_conj(x):  # x quaternion tuple
    return hamilton(hamilton(tq4, x), qinv(tq4))
Cmap = np.arange(N)
for i in inV: Cmap[i] = Qinv[tuple(Fr(c) for c in spine_conj(Q[i]))]
FamCycle = None
for name, Fp in (('refl(t1-t2) refl(t2-t3)', F1), ('inverse', F2)):
    if all(int(Fp[i]) == int(Cmap[i]) for i in inV): FamCycle = (name, Fp)
say("family cycle element of W (extension of conj by tau_4 on V):", FamCycle[0], " order", )
F = FamCycle[1]
def perm_order(p):
    q = p.copy(); k = 1
    while not (q == np.arange(N)).all(): q = p[q]; k += 1
    return k
def orbit_sizes(p):
    seen = np.zeros(N, bool); sz = Counter()
    for i in range(N):
        if seen[i]: continue
        o = [i]; seen[i] = True; j = int(p[i])
        while j != i: o.append(j); seen[j] = True; j = int(p[j])
        sz[len(o)] += 1
    return dict(sz)
say("F: order", perm_order(F), " orbit sizes (size: number):", orbit_sizes(F), " fixed roots:", int((F == np.arange(N)).sum()))
res['F_order'] = perm_order(F); res['F_orbits'] = orbit_sizes(F)
copies = Counter((v[5], v[6], v[7]) for v in R)
COPYSETS = {c: sorted(i for i, v in enumerate(R) if (v[5], v[6], v[7]) == c) for c, n in copies.items() if n == 16}
LAB = {1: (1, 0, 0), 2: (1, 1, 0), 3: (1, 1, 1), 4: (-3, -2, -1)}
cop_of = {}
for c, idxs in COPYSETS.items():
    for i in idxs: cop_of[i] = c
def copy_perm(p):
    out = {}
    for k, c in LAB.items():
        imgs = Counter(cop_of.get(int(p[i])) for i in COPYSETS[c])
        out[k] = dict((str(a), n) for a, n in imgs.items())
    return out
say("F on the copies of the sixteen:", {k: v for k, v in copy_perm(F).items()})

# ---- the structures: pick representatives
def frame_coords_pairing(T):
    return None
def analyse(r, T, label):
    say("=== structure", label, "identity root", R[r])
    # recover a frame: identity r; imag roots = roots orthogonal to r; build frame by using T: choose e1 in V, e2 in V, e12 = T[e1,e2], l in perp
    imagV = [i for i in inV if G[i, r] == 0]
    e1 = imagV[0]
    e2 = next(i for i in imagV if G[i, e1] == 0)
    e12 = int(T[e1, e2])
    perp = [i for i in range(N) if all(G[i, c] == 0 for c in (r, e1, e2, e12))]
    assert e12 in Vset
    l = perp[0]
    fr = [r, e1, e2, e12, l, int(T[e1, l]), int(T[e2, l]), int(T[e12, l])]
    assert all(G[fr[a], fr[b]] == 0 for a in range(8) for b in range(a))
    T2 = make_table(fr)
    assert (T2 == T).all(), "frame does not regenerate the table"
    # imaginary roots
    imag = [i for i in range(N) if G[i, r] == 0]
    say("  imaginary roots (orthogonal to the identity):", len(imag), "; in V:", len(imagV), "; in V-perp:", sum(1 for i in imag if all(G[i, v] == 0 for v in inV)))
    say("  CD frame (1, e1, e2, e12, l, e1 l, e2 l, e12 l) in simple-root coordinates:")
    for a, i in enumerate(fr): say("    f%d" % a, R[i], "in V" if i in Vset else ("in V-perp" if all(G[i, v] == 0 for v in inV) else "mixed"))
    # tau_j in frame: pairings <tau_j, f_k> (times 1/sqrt2 gives coordinates)
    say("  <tau_j, f_k> (tau_j = (1/sqrt2) sum_k <tau_j,f_k> f_k-hat):")
    for j in (1, 2, 3, 4): say("    tau_%d:" % j, [str(ip8(tau[j], R[f])) for f in fr])
    # spine's i, j, k (half differences of roots) in frame: <i,f_k>
    for nm, b in zip("1ijk", basis): say("   spine", nm, [str(ip8(b, R[f])) for f in fr])
    # automorphism group of T inside W(E8): stabiliser of r and T -- count among GRP and F
    # inner maps
    def Lmap(g): return T[g, :]
    def Rmap(g): return T[:, g]
    def conj(g):
        ginv = int(T[g, g]) ; # g^-1 = conj(g) = 2<g,1>1 - g : root index of conj(g)
        gbar = conjroot[g]
        return np.array([int(T[T[g, a], gbar]) for a in range(N)])
    return fr, Lmap, Rmap, conj
# conj map on roots: x-bar = -x + <x,r>r (since <x,r> in {0,+-1,+-2}, real part = <x,r>/2*... x-bar = 2 Re(x) r - x with Re(x)=<x,r>/2)
def make_conjroot(r):
    cr = np.empty(N, dtype=np.int64)
    for a in range(N):
        v = tuple(int(G[a, r]) * R[r][k] - R[a][k] for k in range(8))   # <a,r> r - a  (Re(x) = <a,r>/2, 2 Re(x) r̂ x norm: in root coords: x-bar = <a,r> r/ ... check below
        cr[a] = IDX[v]
    return cr
# check formula: with norm 1 vectors xhat=a/sqrt2, xbar = 2 <xhat, 1hat> 1hat - xhat = (2 * <a,r>/2) r/√2... = (<a,r> r - a)/√2 -> root <a,r> r - a
# careful: <a,r>/2 * 2 =<a,r>; 1hat = r/√2: 2<xhat,1hat>1hat = 2 (<a,r>/2)(r/√2) = <a,r> r/√2 ; xhat = a/√2 -> root (<a,r> r - a)
# ---- representatives: the structures where spine product 'x r^-1 y' (as given) holds, one per identity class
def spine_ok(r, T):
    for a in inV:
        for b in inV:
            w = hamilton(hamilton(Q[a], qinv(Q[r])), Q[b])
            if tuple(Fr(c) for c in w) != tuple(Fr(c) for c in Q[int(T[a, b])]): return False
    return True
good = [(r, T) for r, T in compat if spine_ok(r, T)]
say("compatible products equal to the spine's twist x r^-1 y: ", len(good), "(of", len(compat), ")")
res['spine_hand_count'] = len(good)
nh = {vec_idx(lin((1, tau[j]), (1, tau[k]))) for j in tau for k in tau if j < k}
nh |= {int(NEG[i]) for i in nh}
reps = {}
for r, T in good:
    kind = 'neutral' if r in nh else 'family'
    reps.setdefault(kind, (r, T))
for kind, (r, T) in reps.items():
    conjroot = make_conjroot(r)
    assert all(int(T[conjroot[a], a]) == r and int(T[a, conjroot[a]]) == r for a in range(N)), "conj check"
    fr, Lmap, Rmap, conj = analyse(r, T, kind)
    # automorphism of T in W? count of F
    isaut = all(int(T[F[a], F[b]]) == int(F[T[a, b]]) for a in range(N) for b in range(0, N, 3))
    say("  F is an automorphism of the product:", isaut, "; F fixes the identity:", int(F[r]) == r)
    # g = tau_4 s0 (spine product): root
    s0 = Q[r]; gq = hamilton(tq4, s0)
    g = Qinv[tuple(Fr(c) for c in gq)]
    say("  g = tau_4 * s0 as a root:", R[g], " <g, tau4> =", ip8(R[g], tau[4]), "; g, tau_4 s0 order in loop:", end=" ")
    k = 1; x = g
    while x != r: x = int(T[x, g]); k += 1
    say(k)
    Lg = Lmap(g); Lg2 = Lmap(int(T[g, g])); cg = conj(g)
    for nm, p in (('L_g', Lg), ('L_g^2', Lg2), ('R_g', Rmap(g)), ('conj by g', cg)):
        say("  %-10s order %d, orbit sizes %s, fixed roots %d, equals F: %s, equals F^-1: %s" % (nm, perm_order(p), orbit_sizes(p), int((p == np.arange(N)).sum()), (p == F).all(), (p == F2).all()))
    for nm, p_ in (('L_g^2', Lg2), ('conj by g', cg), ('R_g^2', Rmap(int(T[g, g])))):
        cps = {}
        for c, idxs in COPYSETS.items():
            im = Counter(cop_of.get(int(p_[i])) for i in idxs)
            cps[str(c)] = len(im) == 1 and None not in im
        say("   %s sends each copy (16-set) onto a copy:" % nm, sum(cps.values()), "of 8")
    # which g' give conj = F on V, and on all
    eqV = []; eqAll = []
    for g2 in range(N):
        c2 = conj(g2) if g2 != r else np.arange(N)
        if all(int(c2[i]) == int(F[i]) for i in inV): eqV.append(g2)
        if (c2 == F).all() or (c2 == F2).all(): eqAll.append(g2)
    say("  roots g' with conj(g') = F (or F^-1) on V:", len(eqV), " on all 240:", len(eqAll))
    # conj by the vector tau_4 (rational triple product)
    A = G[:, fr]                              # 2 coords: pairing with frame
    Tc = np.array([ip8(tau[4], R[f]) for f in fr], dtype=object)   # <tau4, f_k>
    Tbar = Tc.copy(); Tbar[1:] = -Tbar[1:]
    codes = {}
    for a in range(N):
        X = A[a]
        # (t x) tbar with t=Tc, coordinates scaled: z_k = (1/4)?? see derivation: <v,f_k> = (1/2) sum S S T X Tbar
        TX = np.einsum('i,j,ijk->k', Tc, X.astype(object), S.astype(object))
        Z = np.einsum('i,j,ijk->k', TX, Tbar, S.astype(object))
        pairing = [Fr(int(z.numerator), int(z.denominator)) / 2 if hasattr(z, 'numerator') else Fr(z) / 2 for z in Z]
        # find root with this pairing
        codes[a] = pairing
    root_by_pair = {tuple(Fr(int(G[b, f])) for f in fr): b for b in range(N)}
    img = {}
    for a in range(N):
        key = tuple(codes[a])
        img[a] = root_by_pair.get(key)
    landed = sum(1 for a in range(N) if img[a] is not None)
    say("  conj by the unit vector tau_4 (tau4 o x o tau4-bar): roots mapped to roots:", landed, "of", N)
    ctau = np.array([img[a] if img[a] is not None else -1 for a in range(N)])
    if landed == N: say("   equals F:", (ctau == F).all(), "; equals F^-1:", (ctau == F2).all(), "; orbit sizes", orbit_sizes(ctau))
    # on V only
    onV = sum(1 for a in inV if img[a] is not None)
    say("   ... of the 24 roots in V mapped to roots:", onV)
    landedset = {a for a in range(N) if img[a] is not None}
    mt = {i for i in range(N) if R[i][5] % 2 == 1}
    say("   landed roots: matter", len(landedset & mt), "non-matter", len(landedset - mt), "; in V", len(landedset & Vset),
        "; c_tau4 = F on V:", all(img[i] == int(F[i]) for i in inV), "; c_tau4 = F^-1 on V:", all(img[i] == int(F2[i]) for i in inV),
        "; c_tau4 = F on all landed:", all(img[a] == int(F[a]) for a in landedset))
    res['rep_' + kind] = dict(identity=R[r], F_is_aut=bool(isaut), conj_tau4_landed=landed, conj_tau4_landed_V=onV, roots_g_conj_eq_F_on_V=len(eqV), roots_g_conj_eq_F=len(eqAll))
    # cosets
    Vg = inV
    Sets = {}
    for x in range(N):
        Sets[x] = frozenset(int(T[g2, x]) for g2 in Vg)
    distinct = Counter(len(s) for s in set(Sets.values()))
    say("  H x sets (H = the 24 units of V; left), sizes:", dict(distinct), " number of distinct sets:", len(set(Sets.values())))
    Sets_r = {x: frozenset(int(T[x, g2]) for g2 in Vg) for x in range(N)}
    say("  x H sets (right), distinct:", len(set(Sets_r.values())))
    # partition via the group generated: orbits under all L_g (g in V) acting repeatedly
    parent = list(range(N))
    def find(a):
        while parent[a] != a: parent[a] = parent[parent[a]]; a = parent[a]
        return a
    for g2 in Vg:
        for x in range(N):
            parent[find(x)] = find(int(T[g2, x]))
    orbs = Counter(find(x) for x in range(N))
    say("  orbits of the group generated by left multiplications of V's units on the 240:", sorted(orbs.values()))
    # blocks: V (24), V-perp roots (24), mixed (192)
    perpV = [i for i in range(N) if all(G[i, v] == 0 for v in inV)]
    mixed = [i for i in range(N) if i not in Vset and i not in set(perpV)]
    matter = {i for i in range(N) if R[i][5] % 2 == 1}
    say("  V:", len(inV), " V-perp:", len(perpV), " mixed:", len(mixed), "; matter (128) in V/V-perp/mixed:", len(matter & Vset), len(matter & set(perpV)), len(matter & set(mixed)))
    # coset pieces of the mixed 192 by the one-sided H x sets
    mixed_sets = set(Sets[x] for x in mixed)
    say("  distinct H x among the mixed 192:", len(mixed_sets), "; sizes", Counter(len(s) for s in mixed_sets))
    # each H x set vs copies / matter
    cnt = Counter()
    for s in set(Sets.values()):
        cnt[(len(s), sum(1 for x in s if x in matter))] += 1
    say("  (size of H x, number of matter roots in it):", dict(cnt))
    # copies: distribution of the 4+4 copies over V, perp, mixed
    for c, idxs in COPYSETS.items():
        pass
    cm = Counter()
    for c, idxs in COPYSETS.items():
        k = [LAB_k for LAB_k, lab in LAB.items() if lab == c]
        nm = ('sixteen %d' % k[0]) if k else 'mirror'
        cm[(nm, 'V' if False else None)] += 0
    for nm_, group in (('V', Vset), ('V-perp', set(perpV)), ('mixed', set(mixed))):
        row = {}
        for c, idxs in COPYSETS.items():
            k = [kk for kk, lab in LAB.items() if lab == c]
            row[('s%d' % k[0]) if k else 'm' + str(c)] = sum(1 for i in idxs if i in group)
        say("   copies of the sixteen in", nm_, ":", row)
pickle.dump(dict(F=F), open('<local-path>', 'wb'))
json.dump(res, open('<local-path>', 'w'), default=str)
