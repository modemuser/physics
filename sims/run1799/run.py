"""Run 1799: E8-blind roots above E8 (E10, E11, E12). Exact integers. Numbering of Physics/SpaceTime/FourNullLinks.lean (G)."""
import itertools, json, numpy as np
N = 12
G = np.zeros((N, N), dtype=object)
for i in range(N):
    G[i, i] = 2
for i in range(10): G[i, i+1] = G[i+1, i] = -1
G[2, 11] = G[11, 2] = -1
E8idx = [0, 1, 2, 3, 4, 5, 6, 11]
n = [[2,4,6,5,4,3,2,1,0,0,0,3],[2,4,6,5,4,3,2,1,1,0,0,3],[2,4,6,5,4,3,2,1,1,1,0,3],[2,4,6,5,4,3,2,1,1,1,1,3]]
n = [np.array(x, dtype=object) for x in n]
ip = lambda u, v: int(u @ G @ v)
def e(i):
    v = np.zeros(N, dtype=object); v[i] = 1; return v
assert all(ip(n[i], n[j]) == (0 if i == j else -1) for i in range(4) for j in range(4))
assert all(ip(n[i], e(k)) == 0 for i in range(4) for k in E8idx)
# which E_k: allowed nodes
def allowed(k):  # E8 -> idx<=6 and 11; E9 adds 7; E10 adds 8; E11 adds 9; E12 adds 10
    return E8idx + list(range(7, 7 + (k - 8)))
def mask_ok(v, k): return all(v[i] == 0 for i in range(N) if i not in allowed(k))
# E8 roots by orbit of simple roots under reflections
sim = [e(i) for i in E8idx]
roots = {tuple(s) for s in sim}; fr = list(roots)
while fr:
    new = []
    for r in fr:
        r = np.array(r, dtype=object)
        for i in E8idx:
            t = r - ip(r, e(i)) * e(i)
            if tuple(t) not in roots: roots.add(tuple(t)); new.append(tuple(t))
    fr = new
roots = {r for r in roots}; roots |= {tuple(-x for x in r) for r in roots}
assert len(roots) == 240, len(roots)
res = {"E8_roots": len(roots)}
def classify(v, cap=100000):
    """Decide root status of a nonzero integer vector in the root lattice, by Weyl reduction. Returns (kind, steps).
    kind: 'real' (reaches a simple root), 'imag' (reaches the fundamental set K), 'no' (mixed signs or wrong norm class), 'cap'."""
    v = np.array(v, dtype=object)
    if all(x >= 0 for x in v): pass
    elif all(x <= 0 for x in v): v = -v
    else: return 'no', 0
    nrm = ip(v, v)
    for st in range(cap):
        p = G @ v
        pos = [i for i in range(N) if p[i] > 0]
        if not pos:
            if nrm == 2: return 'no', st         # cannot happen for a real root's orbit unless simple (handled below)
            supp = [i for i in range(N) if v[i] > 0]
            seen = {supp[0]}; fr = [supp[0]]
            while fr:
                a = fr.pop()
                for b in supp:
                    if b not in seen and G[a, b] != 0: seen.add(b); fr.append(b)
            return ('imag' if len(seen) == len(supp) else 'no'), st
        if nrm == 2 and sum(v) == 1: return 'real', st
        i = pos[0]; v = v - p[i] * e(i)
        if any(x < 0 for x in v): return 'no', st   # left the positive cone: not a root
    return 'cap', cap
# ---- item 1: norm-2 vectors of the E8-complement in E10 (2 links), E11 (3), E12 (4)
def enum_norm2(k, B):
    out = []
    for a in itertools.product(range(-B, B + 1), repeat=k):
        if sum(a[i] * a[j] for i in range(k) for j in range(i + 1, k)) == -1: out.append(a)
    return out
for k, B in ((2, 12), (3, 30), (4, 10)):
    L = enum_norm2(k, B); stats = {'real': 0, 'no': 0, 'imag': 0, 'cap': 0}; nonroots = []; maxsteps = 0
    for a in L:
        v = sum((a[i] * n[i] for i in range(k)), np.zeros(N, dtype=object))
        kind, st = classify(v); stats[kind] += 1; maxsteps = max(maxsteps, st)
        if kind != 'real': nonroots.append(a)
    sums = sorted({sum(a) for a in L})
    res[f"E{8+k}_norm2"] = dict(box=B, count=len(L), stats=stats, maxsteps=maxsteps, s_values=sums, nonroots=nonroots[:20],
        s0_count=sum(1 for a in L if sum(a) == 0), example_s_nonzero=[a for a in L if sum(a) != 0][:6])
    print(f"E{8+k} complement, norm 2, box {B}:", res[f"E{8+k}_norm2"])
# is every simple difference n_i - n_j a real root? (E12)
res["n_i_minus_n_j"] = {f"{i+1}-{j+1}": classify(n[i] - n[j])[0] for i in range(4) for j in range(4) if i != j}
# ---- item 2/3: links as imaginary roots; kδ; level-1 vectors
res["links_class"] = {f"n{i+1}": classify(n[i]) for i in range(4)}
res["links_equal"] = dict(n1_is_delta_of_E9=list(map(int, n[0])), n2_minus_n1=[int(x) for x in n[1]-n[0]], n3_minus_n2=[int(x) for x in n[2]-n[1]], n4_minus_n3=[int(x) for x in n[3]-n[2]])
res["kdelta_class"] = {k: classify(k * n[0])[0] for k in (1, 2, 3, 5)}
# timelike E8-blind imaginary candidates: positive combos with norm < 0
tl = {}
for k in (2, 3, 4):
    c = {'imag': 0, 'no': 0, 'real': 0, 'cap': 0}; ex = []
    for a in itertools.product(range(0, 5), repeat=k):
        if sum(a) == 0 or sum(a) > 6: continue
        v = sum((a[i] * n[i] for i in range(k)), np.zeros(N, dtype=object))
        nm = ip(v, v)
        if nm < 0:
            kind, _ = classify(v); c[kind] += 1
            if kind != 'imag' and len(ex) < 8: ex.append((a, nm, kind))
    tl[f"E{8+k}"] = dict(counts=c, exceptions=ex)
res["timelike_blind_positive_combos(a_i in 0..4, sum<=6)"] = tl
res["n1_plus_n2"] = dict(norm=ip(n[0]+n[1], n[0]+n[1]), kind=classify(n[0]+n[1])[0], two_delta_plus_a9=list(map(int, n[0]+n[1])))
res["w_class"] = dict(norm=ip(sum(n, np.zeros(N, dtype=object)), sum(n, np.zeros(N, dtype=object))), kind=classify(sum(n, np.zeros(N, dtype=object)))[0])
# ---- item 4: alpha_9 = idx 8
a9 = e(8); delta = n[0]
res["alpha9"] = dict(norm=ip(a9, a9), pair_with_240=sorted({ip(a9, np.array(r, dtype=object)) for r in roots}),
    pair_with_delta=ip(a9, delta), pair_with_affine_node=ip(a9, e(7)),
    pairs_with_alpha_plus_n_delta={nn: sorted({ip(a9, np.array(r, dtype=object) + nn * delta) for r in roots}) for nn in (-2, -1, 0, 1, 2)},
    alpha9_plus_r_norms=sorted({ip(a9 + np.array(r, dtype=object), a9 + np.array(r, dtype=object)) for r in roots}),
    alpha9_plus_r_plus_delta_is_root=classify(a9 + np.array(list(roots)[0], dtype=object) + delta)[0])
# an E8-root r (as vector) and r + n delta: real root class
r0 = np.array(sorted(roots)[0], dtype=object)
res["r_plus_ndelta"] = {nn: classify(r0 + nn * delta)[0] if (r0 + nn*delta).min() >= 0 else 'mixed(not positive vector; E9 real)' for nn in (1, 2)}
# all vectors orthogonal to E8 within E12 root lattice are in span of n: check by rank (the Lean theorem); here: all E8 simple pairings zero for e.g. alpha_10, alpha_11? no:
res["alpha10_alpha11_pair_E8"] = {"alpha10": sorted({ip(e(9), np.array(r, dtype=object)) for r in roots}), "alpha11": sorted({ip(e(10), np.array(r, dtype=object)) for r in roots})}
json.dump(res, open(__file__.replace('run.py', 'results.json'), 'w'), indent=1, default=lambda x: str(x))
print(json.dumps({k: v for k, v in res.items() if not k.startswith('E1')}, indent=1, default=str))
