"""run2360: electrons that cannot merge (hard core; a hop onto a nucleon is a swap), with nucleons, on the raster."""
import itertools, json, sys, time
from functools import lru_cache
import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as sla
from physics.light import nucleus as LN
from physics.matter import day_split as DS
t0 = time.time()
def log(*a): print(f"[{time.time()-t0:6.1f}s]", *a, flush=True)
o = LN.nucleus_objects()
POOL = {"p": [tuple(x) for x in o["protons"]], "n": [tuple(x) for x in o["neutrons"]], "h": [tuple(x) for x in o["places"]],
        "e": [tuple(-v for v in x) for x in o["protons"]] + [tuple(-v for v in x) for x in o["places"]]}
NUCLEON = {"p", "n", "h"}
pp = lru_cache(maxsize=None)(DS.pair_parts)
L2 = lambda r: sum(x * x for x in DS.day(r))
NB = [(1,1,0),(1,-1,0),(-1,1,0),(-1,-1,0),(1,0,1),(1,0,-1),(-1,0,1),(-1,0,-1),(0,1,1),(0,1,-1),(0,-1,1),(0,-1,-1)]
FORMS = {"A": (0.0, 0.0, 0.0), "B": (0.0, 0.5, 0.5)}
KAPPAS = [0, 1, 4, 16, 64]; RS = [1, 1836]
def region(R2): return [p for p in itertools.product(range(-3, 4), repeat=3) if sum(p) % 2 == 0 and sum(x*x for x in p) <= R2]
def build(sites, kinds):
    n = len(sites); idx = {s: i for i, s in enumerate(sites)}
    nbr = [[idx.get((s[0]+d[0], s[1]+d[1], s[2]+d[2]), -1) for d in NB] for s in sites]
    states = list(itertools.permutations(range(n), len(kinds))); code = {st: i for i, st in enumerate(states)}
    rows = {"N": [], "e": []}; cols = {"N": [], "e": []}
    for a, st in enumerate(states):
        occ = {x: i for i, x in enumerate(st)}
        for i, x in enumerate(st):
            grp = "e" if kinds[i] == "e" else "N"
            for y in nbr[x]:
                if y < 0: continue
                j = occ.get(y)
                if j is None: new = st[:i] + (y,) + st[i+1:]
                elif (kinds[i] == "e") != (kinds[j] == "e"):
                    lst = list(st); lst[i], lst[j] = y, x; new = tuple(lst)
                else: continue
                rows[grp].append(a); cols[grp].append(code[new])
    N = len(states)
    T = {g: sp.identity(N, format="csr") * 0 for g in rows}
    for g in rows:
        npart = sum((k == "e") == (g == "e") for k in kinds)
        T[g] = sp.identity(N, format="csr") * npart - sp.csr_matrix((np.full(len(rows[g]), 1 / 12), (rows[g], cols[g])), shape=(N, N))
    A1 = np.zeros((n, n))
    for i in range(n):
        for y in nbr[i]:
            if y >= 0: A1[i, y] = 1
    return np.array(states), T, 1 - np.linalg.eigvalsh(A1).max() / 12
def Dvec(sites, states, roots, form):
    S = np.array(sites); D = np.full(len(states), float(sum(L2(r) for r in roots)))
    for i, j in itertools.combinations(range(len(roots)), 2):
        cc, aa, rr = pp(roots[i], roots[j])
        dif = S[states[:, i]] - S[states[:, j]]
        uniq, inv = np.unique(dif, axis=0, return_inverse=True)
        w = np.array([2 * (cc * DS.spread(form[0], tuple(u)) + aa * DS.spread(form[1], tuple(u)) + rr * DS.spread(form[2], tuple(u))) for u in uniq])
        D += w[inv.ravel()]
    return D
def classes(kinds, keep=5):
    groups = {}
    for i, k in enumerate(kinds): groups.setdefault(k, []).append(i)
    seen = {}
    choices = [list(itertools.combinations(POOL[k], len(ix))) for k, ix in groups.items()]
    for combo in itertools.product(*choices):
        roots = [None] * len(kinds)
        for (k, ix), ch in zip(groups.items(), combo):
            for i, r in zip(ix, ch): roots[i] = r
        best = None
        for perm in itertools.product(*[itertools.permutations(ix) for ix in groups.values()]):
            order = [None] * len(kinds)
            for ix, pm in zip(groups.values(), perm):
                for a, b in zip(ix, pm): order[a] = b
            key = tuple(tuple(np.round(pp(roots[order[a]], roots[order[b]]), 6)) for a, b in itertools.combinations(range(len(kinds)), 2))
            best = key if best is None or key < best else best
        seen.setdefault(best, roots)
    return list(seen.values())
CASES = [("F", "deuterium", "he", 13), ("F", "deuterium", "he", 19), ("F", "triton", "hne", 13), ("F", "triton", "hne", 19),
         ("S", "deuterium", "pne", 13), ("F", "helium-3", "hpee", 13), ("F", "helium-4", "hhee", 13),
         ("S", "triton", "pnne", 13), ("S", "helium-3", "ppnee", 13)]
res = {}
for arm, name, kinds, ns in CASES:
    sites = region({13: 2, 19: 4}[ns]); kinds = list(kinds)
    cls = classes(kinds)
    states, T, E1u = build(sites, kinds)
    log(f"{arm} {name} {''.join(kinds)} on {ns} sites: {len(states)} states, {len(cls)} root classes")
    for fk, form in FORMS.items():
        Ds = [Dvec(sites, states, r, form) for r in cls]
        base = [sum(L2(x) for x in r) for r in cls]
        stat = [b - D.min() for b, D in zip(base, Ds)]
        top = np.argsort(stat)[::-1][:5]
        for r_ in RS:
            row = {}
            for kp in KAPPAS:
                best = -1e9
                for c in top:
                    if kp == 0: E = Ds[c].min()
                    else:
                        H = kp * T["N"] + (r_ * kp) * T["e"] + sp.diags(Ds[c])
                        E = sla.eigsh(H, k=1, which="SA", tol=1e-8)[0][0] if H.shape[0] > 400 else np.linalg.eigvalsh(H.toarray())[0]
                    ne = kinds.count("e"); nN = len(kinds) - ne
                    best = max(best, base[c] + kp * E1u * (nN + r_ * ne) - E)
                row[kp] = round(float(best), 4)
            res[f"{arm}|{name}|{ns}|{fk}|{r_}"] = row
            log(f"   form {fk}, r = {r_}: B by kappa {row}")
            json.dump(res, open("sims/run2360/results.json", "w"), indent=1)
log("done")
