"""run 1333: budget kept by one layer of gates on bags, W = 2 and 3 (exact), gate sets A, B, C."""
import itertools, json, numpy as np
from collections import defaultdict

def build(W, gateset):
    nin = 2 * W
    starts = list(itertools.product((0, 1), repeat=nin))
    sg = lambda b: 1 if b == 0 else -1
    X = np.array([[sg(b) for b in s] for s in starts], dtype=np.int16)   # starts x nin
    n1 = X[:, :W].sum(1); n2 = X[:, W:].sum(1)
    srcs = {}
    def add(v): srcs.setdefault(tuple(v), None)
    add(np.ones(len(starts), dtype=np.int16)); add(-np.ones(len(starts), dtype=np.int16))
    for i in range(nin): add(X[:, i]); add(-X[:, i])
    for i in range(nin):
        for j in range(i + 1, nin):
            a, b = X[:, i], X[:, j]
            # truth table value for (bit a, bit b) in sign form; bit 0 -> +1
            for tt in itertools.product((0, 1), repeat=4):
                v = np.array([sg(tt[2 * (1 if x < 0 else 0) + (1 if y < 0 else 0)]) for x, y in zip(a, b)], dtype=np.int16)
                ones = sum(tt)
                isxor = tt in ((0, 1, 1, 0), (1, 0, 0, 1))
                andtype = ones in (1, 3)
                if gateset == "A": ok = True
                elif gateset == "B": ok = not isxor
                elif gateset == "C":
                    nor = (tt == (1, 0, 0, 0)); orr = (tt == (0, 1, 1, 1))
                    ok = nor or orr
                add(v) if ok else None
    return starts, n1, n2, np.array(list(srcs), dtype=np.int16)

def search(W, gateset):
    starts, n1, n2, S = build(W, gateset)
    T = len(starts)
    keys = sorted(set(zip(n1.tolist(), n2.tolist())))
    cid = {k: i for i, k in enumerate(keys)}
    cls = np.array([cid[(a, b)] for a, b in zip(n1.tolist(), n2.tolist())])
    K = len(keys)
    C = np.zeros((T, K), dtype=np.int32); C[np.arange(T), cls] = 1
    size = C.sum(0)
    ns = len(S)
    combos = np.array(list(itertools.combinations_with_replacement(range(ns), W)), dtype=np.int32)
    V = S[combos].sum(1).astype(np.int32)
    csum = V @ C                                  # n x K
    key = V * size[cls][None, :] - csum[:, cls]   # zero iff symmetric part removed
    # group by key
    keyc = np.ascontiguousarray(key.astype(np.int16))
    view = keyc.view(np.dtype((np.void, keyc.dtype.itemsize * keyc.shape[1]))).ravel()
    uniq, inv = np.unique(view, return_inverse=True)
    inv = inv.ravel()
    groups = defaultdict(set)
    for g, row in zip(inv.tolist(), map(tuple, csum.tolist())):
        groups[g].add(row)
    kb = {u.tobytes(): g for g, u in enumerate(uniq)}
    neg = {}
    for g, u in enumerate(uniq):
        arr = np.frombuffer(u.tobytes(), dtype=np.int16)
        ng = kb.get((-arr).astype(np.int16).tobytes())
        if ng is not None: neg[g] = ng
    M = set()
    for g, ng in neg.items():
        for r1 in groups[g]:
            for r2 in groups[ng]:
                tot = np.array(r1) + np.array(r2)
                if np.all(tot % size == 0):
                    M.add(tuple((tot // size).tolist()))
    return keys, M, ns

def analyse(W, gateset):
    keys, M, ns = search(W, gateset)
    K = len(keys)
    nn1 = np.array([k[0] for k in keys]); nn2 = np.array([k[1] for k in keys])
    target = 2 * (nn1 ** 2 + nn2 ** 2)
    Ml = [np.array(m) for m in M]
    # quadratic check
    A = np.stack([np.ones(K), nn1, nn2, nn1 ** 2, nn2 ** 2, nn1 * nn2], 1)
    quad = 0
    for m in Ml:
        co, res, *_ = np.linalg.lstsq(A, m, rcond=None)
        if np.allclose(A @ co, m): quad += 1
    ev = set()
    for a in (1, -1):
        for b in (1, -1):
            ev.add(tuple((a * nn1 + b * nn2).tolist()))
    byvec = defaultdict(list)
    sq = {}
    for m in Ml: byvec[tuple((m ** 2).tolist())].append(m)
    pairs = []
    for m in Ml:
        need = tuple((target - m ** 2).tolist())
        for m2 in byvec.get(need, []): pairs.append((m, m2))
    def isev(m): return tuple(m.tolist()) in ev
    nonev = [(a, b) for a, b in pairs if not (isev(a) and isev(b))]
    # two-level check on polynomial fits of non-event pairs
    two = []
    for a, b in nonev:
        ca = np.linalg.lstsq(A, a, rcond=None)[0]; cb = np.linalg.lstsq(A, b, rcond=None)[0]
        f = lambda x, y, c: c[0] + c[1] * x + c[2] * y + c[3] * x * x + c[4] * y * y + c[5] * x * y
        reach_ok = all(abs(f(x, y, ca) ** 2 + f(x, y, cb) ** 2 - 2 * (x * x + y * y)) < 1e-9
                       for x, y in zip(a.tolist(), b.tolist()))
        grid = range(-2 * W, 2 * W + 1, 2)
        full_ok = all(abs(f(x, y, ca) ** 2 + f(x, y, cb) ** 2 - 2 * (x * x + y * y)) < 1e-9
                      for x in grid for y in grid)
        two.append({"first": a.tolist(), "second": b.tolist(), "coef_first": np.round(ca, 4).tolist(),
                    "coef_second": np.round(cb, 4).tolist(), "level2_on_reachable_ok": bool(reach_ok),
                    "level2_on_all_6wire_counts_ok": bool(full_ok)})
    lin_half = all(np.allclose(2 * np.linalg.lstsq(A, m, rcond=None)[0][1:3], np.round(2 * np.linalg.lstsq(A, m, rcond=None)[0][1:3])) for m in Ml)
    return {"W": W, "gates": gateset, "linear_coefficients_all_in_half_integers": bool(lin_half),
            "non_event_surviving_level2_reachable": sum(d["level2_on_reachable_ok"] for d in two),
            "non_event_surviving_level2_all_counts": sum(d["level2_on_all_6wire_counts_ok"] for d in two), "sources": ns, "distinct_count_functions": len(M),
            "of_them_quadratic_polynomials": quad, "count_pairs_keeping_budget": len(pairs),
            "event_pairs": len(pairs) - len(nonev), "non_event_pairs": len(nonev),
            "non_event_detail": two[:6], "grid": keys}

if __name__ == "__main__":
    out = {}
    for W in (2, 3):
        for gs in ("A", "B", "C"):
            r = analyse(W, gs); out[f"W={W},{gs}"] = r
            print(W, gs, {k: v for k, v in r.items() if k not in ("non_event_detail", "grid")}, flush=True)
            for d in r["non_event_detail"][:3]: print("   ", d)
    json.dump(out, open(__file__.replace("run.py", "results.json"), "w"), indent=1)
