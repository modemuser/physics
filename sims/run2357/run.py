"""run2357: deuteron, triton, helium-3, helium-4 from the day split and the two spreads; singles or deuteron holons."""
import itertools, json, time
import numpy as np
from physics.light import nucleus as LN
from physics.matter import day_split as DS
t0 = time.time()
o = LN.nucleus_objects()
P_, N_, H_ = list(o["protons"]), list(o["neutrons"]), list(o["places"])
C = P_ + N_ + H_; kindZ = [1] * 10 + [0] * 10 + [1] * 5; kindA = [1] * 20 + [2] * 5
n = len(C)
cc = np.zeros((n, n)); aa = np.zeros((n, n)); rr = np.zeros((n, n)); self_ = np.zeros(n)
for i in range(n):
    self_[i] = sum(x * x for x in DS.day(C[i]))
    for j in range(n):
        cc[i, j], aa[i, j], rr[i, j] = DS.pair_parts(C[i], C[j])
nn = (1, 1, 0)
forms = {"A all free": (0.0, 0.0, 0.0), "B 8 Dec (nu, rest mu=1/2)": (0.0, 0.5, 0.5),
         "C nu mu=1/2, rest inside": (0.0, 0.5, 1.0), "D only charge crosses": (0.0, 1.0, 1.0)}
w = {f: tuple(DS.spread(m, nn) if m < 1 else 0.0 for m in mus) for f, mus in forms.items()}
print("neighbour weights (charge, nu, rest):", {f: tuple(round(x, 4) for x in v) for f, v in w.items()}, flush=True)
MEAS = {"deuteron": 2.224, "triton": 8.482, "helium-3": 7.718, "helium-4": 28.296}
def best(Z, Nn, holons_kinds, wf):
    """least D: holons_kinds a tuple of 'p','n','d'; returns (D, contents)"""
    pools = {"p": list(range(0, 10)), "n": list(range(10, 20)), "d": list(range(20, 25))}
    M = cc * wf[0] + aa * wf[1] + rr * wf[2]
    bestD, arg = 1e9, None
    for combo in itertools.product(*[pools[k] for k in holons_kinds]):
        if len(set(combo)) < len(combo): continue
        idx = list(combo)
        D = self_[idx].sum() + M[np.ix_(idx, idx)].sum() - np.trace(M[np.ix_(idx, idx)])
        if D < bestD: bestD, arg = D, combo
    return bestD, arg
nuclei = {"deuteron": [("p", "n"), ("d",)], "triton": [("p", "n", "n"), ("d", "n")], "helium-3": [("p", "p", "n"), ("d", "p")],
          "helium-4": [("p", "p", "n", "n"), ("d", "p", "n"), ("d", "d")]}
res = {}
for f in forms:
    res[f] = {}
    print(f"=== {f}", flush=True)
    for name, ways in nuclei.items():
        A = 4 if name == "helium-4" else (2 if name == "deuteron" else 3)
        row = []
        for hk in ways:
            D, arg = best(None, None, hk, w[f]); row.append((''.join(hk), round(15 * A - D, 4)))
        res[f][name] = row
        print(f"   {name:9s} gain by holding: {row}", flush=True)
    for mode in ("singles", "best"):
        g = {k: (v[0][1] if mode == "singles" else max(x[1] for x in v)) for k, v in res[f].items()}
        rat = [g[k] / g["deuteron"] if g["deuteron"] else float('nan') for k in ("triton", "helium-3", "helium-4")]
        print(f"   {mode:7s}: ratios t, He-3, He-4 to d = {[round(x, 2) for x in rat]}  (measured 3.81, 3.47, 12.72)", flush=True)
print(f"done {time.time()-t0:.0f}s", flush=True)
json.dump(res, open("sims/run2357/results.json", "w"), indent=1)
