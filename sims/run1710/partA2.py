import sys, time, random, itertools, collections; sys.path.insert(0, "<local-path>")
from lib import *
import sympy as sp
Mset = {r: copy_of(r) for r in MATTER}
Mroots = set(MATTER)
# barycentres (exact)
bar = []
for c in range(4):
    rs = [r for r in MATTER if copy_of(r) == c]
    bar.append(tuple(Fr(sum(r[i] for r in rs), 16) for i in range(8)))
print("barycentres", bar)
rootset = {tuple(r): k for k, r in enumerate(RO)}
def perm_matrix(W):  # W numpy int 8x8 (columns images)
    return W
out = {}
for N in RUNGS:
    st = Stab(N)
    t0 = time.time()
    els = []
    for sol in st.extend([], first=False):
        W = np.array(sol, dtype=np.int64)    # images of BASE rows
        els.append(sol)
    print(N, "enumerated", len(els), round(time.time()-t0,1), flush=True)
    # build matrices
    Bm = sp.Matrix([list(map(int, b)) for b in st.base]).T      # 8x9
    piv = Bm.T.rref()[1]; Bp = Bm[:, list(piv)]; Bpinv = Bp.inv()
    Si = sp.Matrix(st.Si.tolist())
    Mats = []
    for sol in els:
        Am = sp.Matrix([list(map(int, a)) for a in sol]).T
        W = Am[:, list(piv)] * Bpinv
        Mats.append(np.array(W.tolist(), dtype=object).astype(np.int64))
    # verification: integer, preserves S and C, maps roots to roots
    ok = True
    for W in Mats:
        if not np.array_equal(W.T @ st.Si @ W, st.Si): ok = False
        if not np.array_equal(W.T @ C8 @ W, C8): ok = False
    # distinct
    keys = {W.tobytes() for W in Mats}
    # classes of order
    def order(W):
        P = W.copy(); k = 1
        while not np.array_equal(P, np.eye(8, dtype=np.int64)):
            P = P @ W; k += 1
        return k
    ords = collections.Counter(order(W) for W in Mats) if len(Mats) < 40000 else None
    # copy action
    acts = collections.Counter(); keepM = 0; tperm = collections.Counter(); keep_t = 0
    barv = [np.array([x for x in b], dtype=object) for b in bar]
    barset = {tuple(b): i for i, b in enumerate(bar)}
    ex3 = []
    for W in Mats:
        # matter set preserved?
        imgs = [tuple(int(x) for x in (W @ np.array(r))) for r in MATTER]
        if all(i in Mroots for i in imgs):
            keepM += 1
            perm = tuple(sorted(set((copy_of(r), copy_of(i)) for r, i in zip(MATTER, imgs))))
            acts[perm] += 1
        # barycentres permuted?
        ib = []
        for b in bar:
            v = tuple(sum(Fr(int(W[i, j])) * b[j] for j in range(8)) for i in range(8))
            ib.append(barset.get(v))
        if None not in ib:
            tperm[tuple(ib)] += 1
    print(N, "ok", ok, "distinct", len(keys), "orders", dict(ords) if ords else None)
    print("   keeps matter set:", keepM, "copy perms:", dict(acts))
    print("   permutes the four barycentres:", sum(tperm.values()), dict(tperm))
    out[N] = dict(order=len(Mats), ok=bool(ok), orders={str(k): v for k, v in (ords or {}).items()},
                  keepM=keepM, matter_copy_perms={str(k): v for k, v in acts.items()},
                  t_perms={str(k): v for k, v in tperm.items()})
    # cross-check: other base order
    st2 = Stab(N, base=list(reversed(BASE)))
    pref = []; o2 = 1
    for i in range(len(st2.base)):
        cs = st2.cands(i, pref); n = 0
        for ci in cs:
            if next(st2.extend(pref + [ROOTS[ci]]), None) is not None: n += 1
        o2 *= n; pref = pref + [st2.base[i]]
    print("   cross-check order with reversed base:", o2)
    out[N]["order_reversed_base"] = o2
    # random W(E8) elements: fraction preserving S
    def rand_w(L=40):
        W = np.eye(8, dtype=np.int64)
        for _ in range(L):
            j = random.randrange(8); R = np.eye(8, dtype=np.int64); R[j, :] -= C8[j, :]
            W = R @ W
        return W
    random.seed(N); hit = 0
    for _ in range(20000):
        W = rand_w()
        if np.array_equal(W.T @ st.Si @ W, st.Si): hit += 1
    print("   random W(E8) words preserving S: %d of 20000 (expected about 20000*%d/696729600 = %.4f)" % (hit, len(Mats), 20000*len(Mats)/696729600))
    out[N]["random_hits"] = hit
json.dump(out, open("<local-path>", "w"), indent=1)
