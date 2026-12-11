"""Run 1136: the link equations for steady fields on a lattice cut into solids (see lab_notes.md)."""
import itertools, math, numpy as np
n = 32; G = np.indices((n,) * 3).astype(float); X = [G[i] - n / 2 for i in range(3)]; r = np.sqrt(sum(x * x for x in X)); rs = np.maximum(r, 1e-9)
sh = lambda f, o: np.roll(f, shift=(-o[0], -o[1], -o[2]), axis=(0, 1, 2))
TYPES = [d for d in itertools.product((0, 1), repeat=3) if any(d)]; TETS = []
for perm in itertools.permutations(range(3)):
    v = [np.zeros(3, int)]
    for a in perm: w = v[-1].copy(); w[a] = 1; v.append(w)
    TETS.append([tuple(int(q) for q in x) for x in v])
EDG = list(itertools.combinations(range(4), 2))
def angles(l):
    """dihedral angles at the six edges of a solid from its six lengths (dict keyed by (i, j))"""
    L = lambda i, j: l[(min(i, j), max(i, j))]; out = {}
    for i, j in EDG:
        kk, ll = [q for q in range(4) if q not in (i, j)]
        ca = (L(i, j) ** 2 + L(i, kk) ** 2 - L(j, kk) ** 2) / (2 * L(i, j) * L(i, kk)); cb = (L(i, j) ** 2 + L(i, ll) ** 2 - L(j, ll) ** 2) / (2 * L(i, j) * L(i, ll)); cg = (L(i, kk) ** 2 + L(i, ll) ** 2 - L(kk, ll) ** 2) / (2 * L(i, kk) * L(i, ll))
        out[(i, j)] = np.arccos(np.clip((cg - ca * cb) / np.sqrt((1 - ca ** 2) * (1 - cb ** 2)), -1, 1))
    return out
def link_eqs(psi, Nc, dl=1e-6):
    fac = {o: sh(psi, o) for o in itertools.product((0, 1), repeat=3)}; Nv = {o: sh(Nc, o) for o in itertools.product((0, 1), repeat=3)}
    tot = {d: np.zeros((n,) * 3) for d in TYPES}; der = {d: np.zeros((n,) * 3) for d in TYPES}
    for v in TETS:
        l = {(i, j): np.linalg.norm(np.array(v[j]) - np.array(v[i])) * fac[v[i]] * fac[v[j]] for i, j in EDG}; Ne = {(i, j): 0.5 * (Nv[v[i]] + Nv[v[j]]) for i, j in EDG}; th = angles(l)
        for i, j in EDG:
            d = tuple(np.array(v[j]) - np.array(v[i])); tot[d] += np.roll(th[(i, j)], shift=v[i], axis=(0, 1, 2))
            lp = dict(l); lp[(i, j)] = l[(i, j)] + dl; lm = dict(l); lm[(i, j)] = l[(i, j)] - dl; tp, tm = angles(lp), angles(lm)
            A = sum(Ne[e] * l[e] * (tp[e] - tm[e]) / (2 * dl) for e in EDG); der[d] += np.roll(A, shift=v[i], axis=(0, 1, 2))
    out = {}
    for d in TYPES:
        Ned = 0.5 * (Nc + sh(Nc, d)); le = np.linalg.norm(d) * psi * sh(psi, d); out[d] = (Ned * (2 * math.pi - tot[d]) - der[d], le)
    return out
def sums(eqs, lo, hi):
    T = Q = 0.0
    for d, (Ge, le) in eqs.items():
        mid = [X[i] + d[i] / 2 for i in range(3)]; rm = np.sqrt(sum(m_ * m_ for m_ in mid)); cs = sum(d[i] * mid[i] for i in range(3)) / (np.linalg.norm(d) * np.maximum(rm, 1e-9)); s_ = (rm >= lo) & (rm < hi)
        T += float((le * Ge)[s_].sum()); Q += float((le * Ge * (3 * cs ** 2 - 1))[s_].sum())
    return T, Q
one = np.ones((n,) * 3); e0 = link_eqs(one, 0.7 * one); print("E0. flat space, clock 0.7 everywhere: largest |G_e| %.1e" % max(np.abs(g).max() for g, _ in e0.values()), flush=True)
mb = 1.2; u = mb / (2 * rs); psi = 1 + u; cases = (("exact field: N = (1 - u)/(1 + u), ruler 1 + u", psi, (1 - u) / (1 + u)), ("clock off: N = 1, ruler 1 + u", psi, one), ("clock to first order: N = 1 - 2u, ruler 1 + u", psi, 1 - 2 * u), ("ruler off: N = (1 - u)/(1 + u), flat space", one, (1 - u) / (1 + u)))
for name, ps, Nc in cases:
    eqs = link_eqs(ps, Nc); T, Q = sums(eqs, 5.5, 12); rows = [sums(eqs, lo, hi) for lo, hi in ((5.5, 7.5), (7.5, 9.5), (9.5, 12))]
    print("%-50s T %+.4f   Q %+.4f   | shells 5.5-7.5, 7.5-9.5, 9.5-12: T %s  Q %s" % (name, T, Q, " ".join("%+.4f" % x[0] for x in rows), " ".join("%+.4f" % x[1] for x in rows)), flush=True)
