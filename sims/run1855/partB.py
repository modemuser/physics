exec(open('<local-path>').read().split("# ---- orbits in E8")[0].replace("say(\"\\n== 1. pairings","say(\"\\n== (setup) pairings"))
import sympy
from sympy.combinatorics import Permutation, PermutationGroup
PW = perm_of(W_MAT); PH = perm_of(H0_MAT)
G_WH = PermutationGroup([Permutation(list(map(int, PW))), Permutation(list(map(int, PH)))])
say("order of <W,H> as permutations of the 240 roots:", G_WH.order(), "; |W(E8)| = 696729600; <W,H> = W(E8):", G_WH.order() == 696729600)
RES['order_WH'] = int(G_WH.order())
# W^k theta
orbk = []
v = th.copy()
for k in range(30):
    i = IDX[tuple(int(x) for x in v)]
    orbk.append(i); v = W_MAT @ v
for nm, i in [('alpha_5', a5), ('alpha_2', a2)]:
    ks = [(k, +1) for k in range(30) if orbk[k] == i] + [(k, -1) for k in range(30) if orbk[k] == int(NEG[i])]
    say("W^k theta = +-", nm, "for (k, sign):", ks)
RES['theta_to_a5'] = [(k, s) for k in range(30) for s, i in ((1, a5), (-1, int(NEG[a5]))) if orbk[k] == i]
RA_ = RA['labels']
say("W^k theta, k = 0..29: (k, root, tick kind, old kind, <.,alpha_2>, <.,gamma>, <.,alpha_5>, in E7_L(=perp theta)):")
rows = []
for k in range(30):
    i = orbk[k]
    rows.append((k, R[i].tolist(), RA_[i]['kind'], lh.classify_root(ROOTS[i]), int(PR[i, a2]), int(PR[i, gI]), int(PR[i, a5]), int(PR[i, thI])))
for r in rows[:30]: say("  ", r)
RES['W_theta_table'] = rows
say("the 30 roots W^k theta: pairing with theta:", collections.Counter(r[7] for r in rows), "; with alpha_5 (SU(2)_R candidate):", collections.Counter(r[6] for r in rows))
# orbit of alpha_2 under W
def orbit(start, gens):
    seen = {start}; fr = [start]
    while fr:
        nf = []
        for x in fr:
            for g in gens:
                y = int(g[x])
                if y not in seen: seen.add(y); nf.append(y)
        fr = nf
    return seen
oa2 = orbit(a2, [PW])
say("W-orbit of alpha_2: size", len(oa2), "; kinds (tick)", dict(collections.Counter(RA_[i]['kind'] for i in oa2)), "; pairing with gamma", collections.Counter(int(PR[i, gI]) for i in oa2), "; with theta", collections.Counter(int(PR[i, thI]) for i in oa2))
# W gamma = -gamma
say("W gamma = -gamma:", (W_MAT @ R[gI] == -R[gI]).all(), "; H alpha_2 = -alpha_2:", (H0_MAT @ R[a2] == -R[a2]).all())
# E12: four ticks and link permutations
Ln = [LINKS_INT[j] for j in range(4)]
C8o = word12(OUT_ORDER_8)
T = [refl12_root(beta[j]) @ C8o for j in range(4)]
Sg = [refl12_root(Ln[i] - Ln[j]) for i in range(4) for j in range(i + 1, 4)]
def inv12(M): return np.rint(np.linalg.inv(M.astype(float))).astype(np.int64)
gens = T + [inv12(t) for t in T] + Sg
assert all((g.T @ C12 @ g == C12).all() for g in gens)
def vorb(start, gens, depth, cap=400000):
    seen = {tuple(start): 0}; fr = [np.array(start)]
    for d in range(1, depth + 1):
        nf = []
        for x in fr:
            for g in gens:
                y = g @ x; t = tuple(int(c) for c in y)
                if t not in seen:
                    seen[t] = d; nf.append(y)
        fr = nf
        if len(seen) > cap: break
    return seen
targets = {n: V[n] for n in names}
say("\n== 1d. E12: group of the four ticks T_j (j = 1..4) and the link permutations S_4 (reflections s_{n_i - n_j}); BFS over roots to depth d")
RES['E12_orbit'] = {}
for start in ['th', 'gam', 'a2', 'a5', 'b1', 's12']:
    seen = vorb(V[start], gens, 6)
    hits = {}
    for n, v in targets.items():
        if n == start: continue
        for sgn in (1, -1):
            t = tuple(int(c) for c in sgn * v)
            if t in seen: hits[n] = min(hits.get(n, 99), seen[t])
    say("  orbit of", start, ": ", len(seen), "roots within depth 6; named roots reached (+-) at depth:", hits)
    RES['E12_orbit'][start] = dict(size=len(seen), hits=hits)
# which sub-groups: S4 alone and T_j alone
for nm, gs in [('S4 only', Sg), ('T_1 only', [T[0], inv12(T[0])]), ('four ticks only', T + [inv12(t) for t in T]), ('s_beta_j only (S_5 of the third A4)', [refl12_root(b) for b in beta])]:
    out = {}
    for start in ['th', 'gam', 'a2', 'a5', 'b1', 's12']:
        seen = vorb(V[start], gs, 6)
        hits = [n for n, v in targets.items() if n != start and (tuple(int(c) for c in v) in seen or tuple(int(-c) for c in v) in seen)]
        out[start] = (len(seen), hits)
    say("  ", nm, ":", out)
    RES['E12_orbit'][nm] = {k: [a, b] for k, (a, b) in out.items()}
json.dump(dict(RES=RES, OUT=OUT), open('<local-path>', 'w'), default=str)
