import sys, time; sys.path.insert(0, "<local-path>")
from lib import *
import sympy as sp
res = {}
for N in RUNGS:
    t0 = time.time()
    st = Stab(N)
    # chain: for each level i, count extendable candidates given identity prefix
    order = 1; sizes = []; gens = []
    pref = []
    for i in range(len(st.base)):
        cs = st.cands(i, pref)
        ext = []
        for ci in cs:
            imgs = pref + [ROOTS[ci]]
            sol = next(st.extend(list(imgs)), None)
            if sol is not None:
                ext.append(ci)
                if not np.array_equal(ROOTS[ci], st.base[i]): gens.append(sol)
        sizes.append(len(ext)); order *= len(ext)
        pref = pref + [st.base[i]]
    print(N, "order", order, "level sizes", sizes, "gens", len(gens), round(time.time()-t0,1), flush=True)
    res[N] = dict(order=order, sizes=sizes, gens=[[list(map(int,v)) for v in g] for g in gens])
json.dump(res, open("<local-path>", "w"))
