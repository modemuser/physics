"""Run 1763 part B: all Coxeter elements (random orders), orbit growth in a fixed frame, geodesic time, rank of the stretch,
and the table of numbers. Adds to results.json (key 'B')."""
import json, random, math, numpy as np, mpmath as mp, sympy as sp
import run as R
from run import *

OUTB = {}
random.seed(1763)

# ---- (3b) many Coxeter elements: scale-free shares of v+ ----
samp = {}
import os
PREV = json.load(open('results.json')).get('B', {}).get('random_coxeter_orders') if os.environ.get('REUSE') else None
for n in (10, 11, 12, 13):
    if PREV: samp = PREV; break
    rows = []; distinct = set()
    for t in range(30):
        order = list(range(n)); random.shuffle(order)
        Rr, loc = R.analyse(n, "rand", order, full=True, dps=50)
        Mx = coxeter(cartan(n), order); distinct.add(str(Mx.tolist()))
        rows.append({"order": order, "share_E8": float(Rr["pairing_share_E8"]),
                     "space_over_time": float(Rr["v+ compl: time-part norm, space-part norm, space/time"][2]),
                     "links_v+": [float(x) for x in Rr["v+ complement part in link basis (normalised to sum 1)"]],
                     "compl_timelike": Rr["v+ complement sign (c.c)"]})
    sh = [r["share_E8"] for r in rows]; st = [r["space_over_time"] for r in rows]
    lm = [max(r["links_v+"])/min(r["links_v+"]) for r in rows]
    samp["E%d" % n] = {"n_orders": len(rows), "share_E8_min": min(sh), "share_E8_max": max(sh),
                       "space_over_time_min": min(st), "space_over_time_max": max(st),
                       "max/min link coordinate range": [min(lm), max(lm)],
                       "all_complement_timelike": all(r["compl_timelike"] == "timelike" for r in rows),
                       "n_distinct_Coxeter_matrices": len(distinct), "n_distinct_share_values(1e-9)": len(set(round(s, 9) for s in sh)),
                       "any_link_symmetric(max/min<1.0001)": any(x < 1.0001 for x in lm)}
    print("E%d" % n, samp["E%d" % n], flush=True)
OUTB["random_coxeter_orders"] = samp

# ---- (4) orbits ----
def dot(C, u, v): return int(np.dot(u, np.dot(C, v)))
def orbit_run(n, orname, K=300):
    mp.mp.dps = 150
    order = orders(n)[orname]
    Rr, loc = R.analyse(n, orname, order, full=True, dps=150)
    C = loc['C']; M = loc['M']; vp = loc['vp']; vm = loc['vm']; lam = loc['lam']; G = loc['G']
    Lm = loc['Lm']; Nmat = loc['Nmat']; q = loc['q']; e8 = loc['e8']; L = loc['L']
    ip = loc['ip']
    out = {"n": n, "order": orname, "K": K}
    def unit(i): v = [0]*n; v[i] = 1; return v
    # starting vectors: null links, E8 root, E9 node root, a far node root, and a random root
    rootrand = np.array(unit(random.randrange(n)), dtype=object)
    for _ in range(25):
        k = random.randrange(n); rootrand = np.dot(refl(C, k), rootrand)
    starts = {"n_1 (null link)": L[0], "n_%d (null link)" % q: L[-1], "E8 simple root 0": unit(0),
              "E9 node (idx 7)": unit(7), "far node idx %d" % (n-2): unit(n-2), "random root": list(rootrand)}
    rows = {}
    for name, x in starts.items():
        x = np.array(x, dtype=object); xx = dot(C, x, x)
        xv = mp.matrix([mp.mpf(int(a)) for a in x])
        Q = -(xv.T*G*vp)[0]*(xv.T*G*vm)[0]   # x = a v+ + b v- + r, a = -(x.v-), b = -(x.v+); x.T^k x -> a (x.v+) lam^k = -(x.v+)(x.v-) lam^k
        # s_k = x . T^k x, tracked exactly
        s = []; xk = x.copy()
        for k in range(K+1):
            s.append(dot(C, x, xk)); xk = np.dot(M, xk)
        ks = [20, 50, 100, 200, 300]; ks = [k for k in ks if k <= K]
        ratios = [mp.nstr(mp.mpf(s[k])/lam**k, 12) for k in ks]
        row = {"x.x": xx, "Q_predicted_(x.v+)(x.v-)/(v+.v-)": mp.nstr(Q, 12), "s_k/lambda^k at k=%s" % ks: ratios}
        if xx == 2:
            tau = [mp.nstr(mp.acosh(mp.mpf(s[k])/2)/k, 10) if s[k] > 2 else None for k in ks]
            row["geodesic_time arccosh(x.T^k x /2)/k"] = tau
            row["log lambda"] = mp.nstr(mp.log(lam), 10)
            if s[K] > 2 and s[K-50] > 2:
                row["slope [arccosh(s_300/2)-arccosh(s_250/2)]/50"] = mp.nstr((mp.acosh(mp.mpf(s[K])/2)-mp.acosh(mp.mpf(s[K-50])/2))/50, 12)
            row["x.T^k x sign for k"] = "positive" if all(s[k] > 2 for k in ks) else "mixed"
        else:
            row["(x_k - x)^2 = -2 s_k / lambda^k at ks"] = [mp.nstr(-2*mp.mpf(s[k])/lam**k, 10) for k in ks]
        # also check lambda^-k squeeze: s_{-k} via inverse? (T^-1 orbit) skip; use separation of T^k x from T^(k+1) x: constant
        xk1 = np.dot(M, x); d0 = None
        sep = []
        xa = x.copy()
        for k in range(6):
            xb = np.dot(M, xa); dd = xa-xb; sep.append(dot(C, dd, dd)); xa = xb
        row["(T^k x - T^(k+1) x)^2 for k=0..5 (isometry: constant)"] = sep
        rows[name] = row
    out["starts"] = rows
    # K subspace: kernel of Salem factor(T) -> bounded vectors
    cp = charpoly(M); cyc, sal = split_factors(cp)
    Msym = sp.Matrix(M.tolist())
    Sx = sp.zeros(n, n); powm = sp.eye(n)
    for c in reversed(sal.all_coeffs()): pass
    coeffs = [int(c) for c in sal.all_coeffs()][::-1]  # ascending
    for c in coeffs:
        Sx += c*powm; powm = powm*Msym
    out["dim of Salem (stretched) subspace = ker f_Salem(T)"] = len(Sx.nullspace())
    cycpoly = sp.Poly(sp.quo(cp.as_expr(), sal.as_expr(), X), X)
    Cx = sp.zeros(n, n); powm = sp.eye(n)
    for c in [int(c) for c in cycpoly.all_coeffs()][::-1]:
        Cx += c*powm; powm = powm*Msym
    kb = Cx.nullspace()
    out["dim of the bounded (cyclotomic) subspace = ker p_cyc(T)"] = len(kb)
    # growth in a fixed frame of the null-link basis: ensemble of random roots, rank of limit of c_k / lambda^k
    ens = []
    for t in range(150):
        r = np.array(unit(random.randrange(n)), dtype=object)
        for _ in range(random.randrange(5, 40)):
            r = np.dot(refl(C, random.randrange(n)), r)
        ens.append(r)
    kk = 120
    Tk = np.eye(n, dtype=object)
    for _ in range(kk): Tk = np.dot(M, Tk)
    Ninv = Nmat**-1
    cols_c = []; cols_e = []; cols_all = []
    for r in ens:
        rk = np.dot(Tk, r)
        rkm = mp.matrix([mp.mpf(int(a)) for a in rk])
        b = Ninv*mp.matrix([ip(Lm[i], rkm) for i in range(q)])
        cols_c.append([b[i]/lam**kk for i in range(q)])
        cols_all.append([rkm[i]/lam**kk for i in range(n)])
    Cm = mp.matrix(cols_c); Am = mp.matrix(cols_all)
    sc = mp.svd_r(Cm, compute_uv=False); sa = mp.svd_r(Am, compute_uv=False)
    out["ensemble(150 random roots), k=120: singular values of c_k/lambda^k (complement, link coords)"] = [mp.nstr(x, 6) for x in sc]
    out["same for all n root coordinates: x_k/lambda^k"] = [mp.nstr(x, 6) for x in sa]
    # direction of growth in link coordinates at k=120 vs v+ complement direction
    top_dir = [mp.nstr(v/sum(cols_c[0]), 8) for v in cols_c[0]]
    out["c_k/sum for first root at k=120 (link coords)"] = top_dir
    out["v+ complement link coords normalised"] = Rr["v+ complement part in link basis (normalised to sum 1)"]
    # bounded transverse part: orthogonal-complement-of-plane component of x_k stays bounded
    B = loc['B']
    tr = []
    for k in (0, 40, 80, 160):
        Tk2 = np.eye(n, dtype=object)
        for _ in range(k): Tk2 = np.dot(M, Tk2)
        xk = mp.matrix([mp.mpf(int(a)) for a in np.dot(Tk2, ens[0])])
        # transverse part: x_k - a v+ - b v-, a = -(x.v-), b = -(x.v+)
        a = -(xk.T*G*vm)[0]; b = -(xk.T*G*vp)[0]
        rr = xk - a*vp - b*vm
        tr.append((k, mp.nstr(mp.sqrt((rr.T*G*rr)[0]), 8), mp.nstr(abs(a), 8), mp.nstr(abs(b), 8)))
    out["x_k = a_k v+ + b_k v- + r_k for one root: (k, |r_k|, |a_k|, |b_k|)"] = tr
    return out

OUTB["orbits"] = {}
for n in (10, 12, 13):
    OUTB["orbits"]["E%d" % n] = orbit_run(n, "bipartite")
    print(json.dumps(OUTB["orbits"]["E%d" % n], indent=1, default=str)[:6000], flush=True)

# ---- (5) numbers ----
mp.mp.dps = 50
plastic = mp.findroot(lambda t: t**3 - t - 1, 1.3247)
tab = {}
for n in [10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 25, 38, 61, 68]:
    C = cartan(n); M = coxeter(C, list(range(n))); cp = charpoly(M); cyc, sal = split_factors(cp)
    rts = mp.polyroots([int(c) for c in sal.all_coeffs()], maxsteps=3000, extraprec=3000)
    lam = max(mp.re(r) for r in rts if abs(mp.im(r)) < 1e-30)
    tab["E%d" % n] = {"lambda": mp.nstr(lam, 12), "logλ per turn": mp.nstr(mp.log(lam), 10),
                      "30 turns (day) logλ": mp.nstr(30*mp.log(lam), 8), "λ^30": mp.nstr(lam**30, 8),
                      "120 turns": mp.nstr(120*mp.log(lam), 8), "cyclotomic": cyc,
                      "salem_degree": sal.degree(), "pairs": (sal.degree()-2)//2}
    print(n, tab["E%d" % n], flush=True)
tab["limit_plastic"] = {"lambda": mp.nstr(plastic, 12), "logλ": mp.nstr(mp.log(plastic), 10), "30 logλ": mp.nstr(30*mp.log(plastic), 8),
                        "λ^30": mp.nstr(plastic**30, 8)}
OUTB["numbers"] = tab

d = json.load(open("results.json")); d["B"] = OUTB
json.dump(d, open("results.json", "w"), indent=1, default=str)
