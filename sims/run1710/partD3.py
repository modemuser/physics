import sys, collections; sys.path.insert(0, "<local-path>")
from lib import *
import sympy as sp
D = json.load(open("partD_S.json"))
Cm = sp.Matrix(C8.tolist()); TH = sp.Matrix(list(e8.THETA))
bar = []
for c in range(4):
    rs = [r for r in MATTER if copy_of(r) == c]
    bar.append(sp.Matrix([sum(Fr(r[i]) for r in rs)/16 for i in range(8)]) if False else sum((sp.Matrix(r) for r in rs), sp.zeros(8,1))/16)
out = {}
for key in ("S8", "S18", "S10"):
    Sm = [[Fr(x) for x in row] for row in D[key]]
    st = Stab(61, Sover=Sm)
    pref = []; order = 1; sizes = []
    for i in range(len(st.base)):
        cs = st.cands(i, pref); n = 0
        for ci in cs:
            if next(st.extend(pref + [ROOTS[ci]]), None) is not None: n += 1
        sizes.append(n); order *= n; pref = pref + [st.base[i]]
    print(key, "stabiliser order in W(E8):", order, sizes, flush=True)
    out[key] = dict(order=order, sizes=sizes)
    # matter-keeping elements: enumerate if small
    if order <= 30000:
        import itertools
        Mroots = set(MATTER); keep = collections.Counter()
        Bm = sp.Matrix([list(map(int, b)) for b in st.base]).T
        piv = Bm.T.rref()[1]; Bpinv = Bm[:, list(piv)].inv()
        n_el = 0
        for sol in st.extend([], first=False):
            Am = sp.Matrix([list(map(int, a)) for a in sol]).T
            W = np.array((Am[:, list(piv)]*Bpinv).tolist(), dtype=object).astype(np.int64); n_el += 1
            imgs = [tuple(int(x) for x in W @ np.array(r)) for r in MATTER]
            if all(i in Mroots for i in imgs):
                p = {}
                for r, i in zip(MATTER, imgs): p.setdefault(copy_of(r), set()).add(copy_of(i))
                keep[tuple(next(iter(p[c])) for c in range(4))] += 1
        print("   enumerated", n_el, "matter-preserving elements and copy perms:", dict(keep))
        out[key]["keep"] = {str(k): v for k, v in keep.items()}
    # S(t_a, theta), S(t_a,t_b) with theta reading
    Sx = sp.Matrix([[sp.Rational(x.numerator, x.denominator) for x in row] for row in Sm])
    print("   S(t_a, theta) =", [str((bar[a].T*Sx*TH)[0,0]) for a in range(4)], " (t_a,theta)_E8 =", [str((bar[a].T*Cm*TH)[0,0]) for a in range(4)])
    out[key]["S_t_theta"] = [str((bar[a].T*Sx*TH)[0,0]) for a in range(4)]
json.dump(out, open("partD3.json", "w"), indent=1)
