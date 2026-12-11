"""Run 1148: gaps round the links of a cubic lattice of solids, three link rules, read cell by cell (see lab_notes.md)."""
import itertools, math, json, os, numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); n = 32; G = np.indices((n,) * 3).astype(float); XC = [G[i] - n / 2 for i in range(3)]
mb, Rb = 1.2, 4.0
def ufield(P):
    r = np.sqrt(sum(p * p for p in P)); rs = np.maximum(r, 1e-9); return np.where(r < Rb, mb / (4 * Rb) * (3 - r ** 2 / Rb ** 2), mb / (2 * rs))
def Lsq(P, flat=False): return (1 + (0 if flat else 1) * ufield(P)) ** 4
r = np.sqrt(sum(x * x for x in XC)); u = ufield(XC); psi = 1 + u; rho = np.where(r < Rb, 3 * mb / (4 * math.pi * Rb ** 3), 0.0)
sh = lambda f, o: np.roll(f, shift=(-int(o[0]), -int(o[1]), -int(o[2])), axis=(0, 1, 2))            # value at x + o
TYPES = [d for d in itertools.product((0, 1), repeat=3) if any(d)]
TETS = []
for perm in itertools.permutations(range(3)):
    v = [np.zeros(3, int)]
    for a in perm: w = v[-1].copy(); w[a] = 1; v.append(w)
    TETS.append(v)
E3 = np.eye(3)
def sigma(rule, oi, D, flat=False):
    """squared length of the link from x + oi with step D, as an array over x"""
    D = np.array(D, float); D2 = float(D @ D); Pi = [XC[a] + oi[a] for a in range(3)]; Pj = [Pi[a] + D[a] for a in range(3)]
    if rule == "prod": return D2 * np.sqrt(Lsq(Pi, flat) * Lsq(Pj, flat))
    if rule == "full":
        Pm = [Pi[a] + D[a] / 2 for a in range(3)]; h = 1e-3; L0 = Lsq(Pm, flat)
        grad = [(Lsq([Pm[b] + h * E3[a][b] for b in range(3)], flat) - Lsq([Pm[b] - h * E3[a][b] for b in range(3)], flat)) / (2 * h) for a in range(3)]
        k = 0.05; dd = (Lsq([Pm[b] + k * D[b] for b in range(3)], flat) + Lsq([Pm[b] - k * D[b] for b in range(3)], flat) - 2 * L0) / k ** 2
        return L0 * D2 + (0.5 * D2 * dd - D2 ** 2 * sum(g * g for g in grad) / (4 * L0)) / 12
    Li, Lj = Lsq(Pi, flat), Lsq(Pj, flat); dd = (Lsq([Pj[a] + D[a] for a in range(3)], flat) - Lj - Li + Lsq([Pi[a] - D[a] for a in range(3)], flat)) / 2
    def g2(P):
        L0 = Lsq(P, flat); return sum(((Lsq([P[b] + E3[a][b] for b in range(3)], flat) - Lsq([P[b] - E3[a][b] for b in range(3)], flat)) / 2) ** 2 for a in range(3)) / L0
    return 0.5 * (Li + Lj) * D2 - D2 * dd / 12 - D2 ** 2 * 0.5 * (g2(Pi) + g2(Pj)) / 48
def gaps(rule, flat=False):
    tot = {d: np.zeros((n,) * 3) for d in TYPES}; S = {}
    def sg(oi, oj):
        key = (tuple(int(q) for q in oi), tuple(int(q) for q in oj))
        if key not in S: S[key] = sigma(rule, key[0], np.array(key[1]) - np.array(key[0]), flat)
        return S[key]
    for v in TETS:
        s2 = lambda i, j: sg(v[min(i, j)], v[max(i, j)]); L = lambda i, j: np.sqrt(s2(i, j))
        for i, j in itertools.combinations(range(4), 2):
            kk, ll = [q for q in range(4) if q not in (i, j)]
            ca = (s2(i, j) + s2(i, kk) - s2(j, kk)) / (2 * L(i, j) * L(i, kk)); cb = (s2(i, j) + s2(i, ll) - s2(j, ll)) / (2 * L(i, j) * L(i, ll)); cg = (s2(i, kk) + s2(i, ll) - s2(kk, ll)) / (2 * L(i, kk) * L(i, ll))
            th = np.arccos(np.clip((cg - ca * cb) / np.sqrt((1 - ca ** 2) * (1 - cb ** 2)), -1, 1)); d = tuple(int(q) for q in (v[j] - v[i])); o = tuple(int(q) for q in v[i])
            tot[d] += np.roll(th, shift=o, axis=(0, 1, 2))                 # the angle of the solid based at x belongs to the link based at x + o
    eps = {d: 2 * math.pi - tot[d] for d in TYPES}; ln = {d: np.sqrt(sg((0, 0, 0), d)) for d in TYPES}
    return eps, ln
def cell_reading(eps, ln):
    T = np.zeros((3, 3) + (n,) * 3)
    for d in TYPES:
        C = eps[d] / ln[d]; zeros = [a for a in range(3) if d[a] == 0]; acc = np.zeros((n,) * 3)
        for o in itertools.product((0, 1), repeat=len(zeros)):
            off = [0, 0, 0]
            for a, q in zip(zeros, o): off[a] = q
            acc += sh(C, off)
        acc /= 2 ** len(zeros)
        for a in range(3):
            for b in range(3): T[a, b] -= d[a] * d[b] * acc
    return T
def exact_G():
    """G^ab sqrt(g) at the cubes' centres for g = psi^4 delta"""
    Pc = [XC[a] + 0.5 for a in range(3)]; h = 1e-3; lam = lambda P: np.log(1 + ufield(P)); l0 = lam(Pc)
    sP = lambda a, s_: [Pc[b] + s_ * E3[a][b] for b in range(3)]
    g1 = [(lam(sP(a, h)) - lam(sP(a, -h))) / (2 * h) for a in range(3)]; H = np.zeros((3, 3) + (n,) * 3); k = 0.02
    for a in range(3):
        for b in range(3):
            pp = [Pc[c] + k * (E3[a][c] + E3[b][c]) for c in range(3)]; pm = [Pc[c] + k * (E3[a][c] - E3[b][c]) for c in range(3)]; mp = [Pc[c] - k * (E3[a][c] - E3[b][c]) for c in range(3)]; mm = [Pc[c] - k * (E3[a][c] + E3[b][c]) for c in range(3)]
            H[a, b] = (lam(pp) - lam(pm) - lam(mp) + lam(mm)) / (4 * k * k)
    lapl = H[0, 0] + H[1, 1] + H[2, 2]; gg = sum(q * q for q in g1); ps = np.exp(l0); R = np.zeros_like(H)
    for a in range(3):
        for b in range(3): R[a, b] = -2 * H[a, b] + 4 * g1[a] * g1[b] - (2 * lapl + 4 * gg) * (a == b)
    Rs = (R[0, 0] + R[1, 1] + R[2, 2]) / ps ** 4; Gd = np.array([[R[a, b] - 0.5 * ps ** 4 * Rs * (a == b) for b in range(3)] for a in range(3)])
    return Gd / ps ** 2, np.sqrt(sum(p * p for p in Pc))
OUT = {}
for rule in ("prod", "full", "latt"):
    e0, _ = gaps(rule, flat=True); print("Q0. flat space, %s: largest gap %.1e" % (rule, max(np.abs(e).max() for e in e0.values())))
res = {rule: gaps(rule) for rule in ("prod", "full", "latt")}; inn = r < 5.5; mid = (r >= 5.5) & (r < 13); ring = (r >= 7) & (r < 12); want = 8 * math.pi * float((psi * rho).sum())
for rule, (eps, ln) in res.items():
    Kd = sum(eps[d] * ln[d] for d in TYPES)
    print("Q1. %s: gaps within 5.5 cells over 8 pi sum(psi rho): %.4f; between 5.5 and 13 cells: %+.2f%% of the inner total" % (rule, Kd[inn].sum() / want, 100 * Kd[mid].sum() / Kd[inn].sum())); OUT["Q1_" + rule] = [float(Kd[inn].sum() / want), float(Kd[mid].sum() / Kd[inn].sum())]
ef = np.concatenate([res["full"][0][d][ring] for d in TYPES]); rmsf = np.sqrt((ef ** 2).mean())
for rule in ("prod", "latt"):
    e = np.concatenate([res[rule][0][d][ring] for d in TYPES]); print("Q2. single gaps between 7 and 12 cells: %s against full: rms difference %.1f%% of the full rule's rms (%.2e)" % (rule, 100 * np.sqrt(((e - ef) ** 2).mean()) / rmsf, rmsf)); OUT["Q2_" + rule] = float(np.sqrt(((e - ef) ** 2).mean()) / rmsf)
Gex, rc = exact_G(); ringc = (rc >= 7) & (rc < 12); far = (rc >= 9.5) & (rc < 12); near = (rc >= 7) & (rc < 9.5)
tr_ex = np.sqrt(((sum(Gex[a, a] for a in range(3))) ** 2)[ringc].mean())
for rule, (eps, ln) in res.items():
    T = cell_reading(eps, ln); err = lambda msk: np.sqrt(((T - Gex) ** 2)[:, :, msk].mean()) / np.sqrt((Gex ** 2)[:, :, msk].mean())
    off = np.sqrt((T[0, 1] ** 2 + T[1, 2] ** 2 + T[0, 2] ** 2)[ringc].mean()) / np.sqrt((Gex[0, 1] ** 2 + Gex[1, 2] ** 2 + Gex[0, 2] ** 2)[ringc].mean())
    print("Q3. six numbers at a cell, %s: rms difference from the exact field's over its rms: %.1f%% (7 to 9.5 cells %.1f%%, 9.5 to 12 cells %.1f%%); size of the off-diagonal entries over the exact ones %.3f" % (rule, 100 * err(ringc), 100 * err(near), 100 * err(far), off)); OUT["Q3_" + rule] = [float(err(ringc)), float(err(near)), float(err(far)), float(off)]
print("    exact field there: rms entry %.2e" % np.sqrt((Gex ** 2)[:, :, ringc].mean()))
json.dump(OUT, open(os.path.join(HERE, "res.json"), "w"), indent=1)
