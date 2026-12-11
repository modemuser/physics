exec(open('<local-path>').read().split("# W^k theta")[0].split("import sympy")[0])
import sympy as sp
PW = perm_of(W_MAT); PH = perm_of(H0_MAT)
RA_ = RA['labels']
Ln = [LINKS_INT[j] for j in range(4)]
C8o = word12(OUT_ORDER_8)
T = [refl12_root(beta[j]) @ C8o for j in range(4)]
Sg = [refl12_root(Ln[i] - Ln[j]) for i in range(4) for j in range(i + 1, 4)]
# invariants: vectors u with g u = u for all T_j, S4 (acting on column coordinates, simple-root basis) ; and covectors (invariant linear forms) w with w g = w
M = sp.Matrix(np.vstack([(g - np.eye(12, dtype=np.int64)) for g in T + Sg]).tolist())
ns = M.nullspace()
say("== 1e. invariants of the group <T_1..T_4, S_4> on the E12 root lattice: fixed vectors, dim", len(ns))
fixed = [np.array([int(x) for x in (v * sp.ilcm(*[sp.fraction(c)[1] for c in v])).T.tolist()[0]]) for v in ns]
for f in fixed: say("   fixed vector", f.tolist(), "norm", ip12(f, f))
for nm in names:
    say("   ", nm, [ip12(V[nm], f) for f in fixed])
# deeper BFS from theta and gamma with ticks and S4
def vorb(start, gens, depth, cap=300000):
    seen = {tuple(start): 0}; fr = [np.array(start)]
    for d in range(1, depth + 1):
        nf = []
        for x in fr:
            for g in gens:
                y = g @ x; t = tuple(int(c) for c in y)
                if t not in seen: seen[t] = d; nf.append(y)
        fr = nf
        if len(seen) > cap: break
    return seen, d
def inv12(M): return np.rint(np.linalg.inv(M.astype(float))).astype(np.int64)
gens = T + [inv12(t) for t in T] + Sg
for start in ['th', 'gam']:
    seen, d = vorb(V[start], gens, 9)
    hits = {n: min(seen.get(tuple(int(s * c) for c in V[n]), 99) for s in (1, -1)) for n in names if n != start}
    say("  deeper BFS", start, ": depth", d, "size", len(seen), "hits", {k: v for k, v in hits.items() if v < 99})
# the roots of E8 type reached: how many of the orbit of theta lie in E8 (link part 0)?
seen, d = vorb(V['th'], gens, 7)
inE8 = [k for k in seen if all(c == 0 for c in k[8:]) ] if False else None
RES['invariants_fixed'] = [f.tolist() for f in fixed]
json.dump(dict(RES=RES, OUT=OUT), open('<local-path>', 'w'), default=str)
def modorb(start, gens, p):
    s = tuple(int(c) % p for c in start); seen = {s}; fr = [np.array(s)]
    while fr:
        nf = []
        for x in fr:
            for g in gens:
                y = (g @ x) % p; t = tuple(int(c) for c in y)
                if t not in seen: seen.add(t); nf.append(y)
        fr = nf
    return seen
for p in (2, 3):
    orbs = {}
    for n in names:
        o = modorb(V[n], gens, p)
        orbs[n] = o
    say("mod", p, "orbit sizes", {n: len(o) for n, o in orbs.items()})
    for n in names:
        say("   ", n, "mod", p, "orbit contains (+-):", [m for m in names if m != n and (tuple(int(c) % p for c in V[m]) in orbs[n] or tuple(int(-c) % p for c in V[m]) in orbs[n])])
    RES['mod%d' % p] = {n: [m for m in names if m != n and (tuple(int(c) % p for c in V[m]) in orbs[n] or tuple(int(-c) % p for c in V[m]) in orbs[n])] for n in names}
json.dump(dict(RES=RES, OUT=OUT), open('<local-path>', 'w'), default=str)
