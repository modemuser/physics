import sys; sys.path.insert(0, "<local-path>")
exec(open("<local-path>").read().split("for a, b, d in itertools.combinations(RUNGS, 3):")[0])
import mpmath as mp
res = {}
print("---- B5 (added after seeing B vanish): loops with the middle form F-twisted, F8 = product of mirrors 2,3,5,7 (other hand)")
F8 = orth(Fm)
Pt = {n: F8 @ Pin[n] @ F8 for n in RUNGS}; Ot = {n: F8 @ On[n] @ F8 for n in RUNGS}
allv = []
for a, b, d in itertools.combinations(RUNGS, 3):
    zO = trC(H(On[a]) @ H(Ot[b]) @ H(On[d])); zP = trC(H(Pin[a]) @ H(Pt[b]) @ H(Pin[d]))
    w = np.linalg.eigvals(Pin[a] @ Pt[b] @ Pin[d]); w = [z for z in w if abs(z) > 1e-10]
    phs = sorted(set(round(abs(float(np.angle(z))), 9) for z in w if abs(np.angle(z)) > 1e-9))
    print((a, b, d), "z_O", np.round(zO, 6), "phase/pi", round(np.angle(zO) / np.pi, 6), pi_ratio(np.angle(zO)), "| z_Pi", np.round(zP, 6), "phase/pi", round(np.angle(zP) / np.pi, 6), pi_ratio(np.angle(zP)), "| eig phases", phs)
    allv += [abs(np.angle(zO)), abs(np.angle(zP))] + phs
    res["%d,%d*,%d" % (a, b, d)] = dict(zO=[zO.real, zO.imag], zP=[zP.real, zP.imag], eigphases=phs)
nz = [x for x in allv if x > 1e-9]
print("nonzero phases (rad):", sorted(round(x, 6) for x in nz))
print("closest to 2/9 rad:", min(nz, key=lambda x: abs(x - 2 / 9)) if nz else None, " closest to 4pi/9:", min(nz, key=lambda x: abs(x - 4 * np.pi / 9)) if nz else None)
json.dump(res, open("<local-path>", "w"), indent=1)
# ---------------- E
print("---- E: the eight orbit forms M_a = sum_k (c^k alpha_a)(c^k alpha_a)^T C on E8 (exact)")
x = sp.symbols("x")
Tc = sp.Matrix(T8)
Mf = {}
for a in range(1, 9):
    r = e(a); M = sp.zeros(8, 8); v = r
    for k in range(30):
        M += v * v.T; v = Tc * v
    assert v == r
    Mf[a] = M * C       # acts on coordinate columns: x -> sum rho <rho, x>
    cp = sp.factor(Mf[a].charpoly(x).as_expr()); print("node", a, "charpoly M_a:", cp)
    res["E_charpoly_%d" % a] = str(cp)
q1 = sp.Poly(x**4 - 30*x**3 + 240*x**2 - 720*x + 720, x)
mp.mp.dps = 60
def rootsof(p): return sorted([mp.mpf(str(sp.N(z, 60))) for z in sp.Poly(p, x).nroots(n=60, maxsteps=200) if abs(sp.im(z)) < 1e-40] if False else [mp.re(z) for z in mp.polyroots([mp.mpf(int(c)) for c in sp.Poly(p, x).all_coeffs()], maxsteps=500, extraprec=200)])
# find the second quartic from node 8's charpoly
cp8 = sp.factor_list(Mf[8].charpoly(x).as_expr())
print("factors node 8:", cp8)
q2 = [f for f, m in cp8[1]][0]
print("q2 =", q2, " q1 =", q1.as_expr())
r1 = rootsof(q1.as_expr()); r2 = rootsof(q2)
print("roots set1", [mp.nstr(z, 10) for z in r1], "set2", [mp.nstr(z, 10) for z in r2])
print("sum", mp.nstr(sum(r1), 12), mp.nstr(sum(r2), 12), "prod", mp.nstr(mp.fprod(r1), 12), mp.nstr(mp.fprod(r2), 12))
res["E_q1"] = str(q1.as_expr()); res["E_q2"] = str(q2)
print("discriminants", sp.discriminant(q1.as_expr(), x), sp.factorint(int(sp.discriminant(q1.as_expr(), x))), "|", sp.discriminant(q2, x), sp.factorint(int(sp.discriminant(q2, x))))
# same field? pslq: y_b in span{1,y_a,y_a^2,y_a^3}
rel = []
for ya in r1:
    for yb in r2:
        v = mp.pslq([yb, 1, ya, ya**2, ya**3], maxcoeff=10**6, maxsteps=100000)
        if v: rel.append((mp.nstr(ya, 8), mp.nstr(yb, 8), v)); break
print("PSLQ relations (each y_b as a cubic poly in y_a):", rel[:4])
res["E_pslq"] = [str(r) for r in rel]
# pairings by bijection
import itertools as it
for name, f in (("sum", lambda p, q: p + q), ("product", lambda p, q: p * q), ("ratio", lambda p, q: p / q)):
    best = None
    for perm in it.permutations(range(4)):
        vals = [f(r1[i], r2[perm[i]]) for i in range(4)]
        spread = (max(vals) - min(vals)) / abs(sum(vals) / 4)
        if best is None or spread < best[0]: best = (spread, perm, vals)
    print("best bijection with constant", name, ": relative spread", mp.nstr(best[0], 6), [mp.nstr(v, 8) for v in best[2]])
    res["E_pair_" + name] = float(best[0])
# shares: of g, of R = sqrt(g), of g/(1+g), of 1/(1+g), matter counts
def sh(f): 
    s1 = sum(f(y) for y in r1); s2 = sum(f(y) for y in r2); return s1 / (s1 + s2)
for nm, f in (("g", lambda y: y), ("R=sqrt g", lambda y: mp.sqrt(y)), ("g/(1+g)", lambda y: y / (1 + y)), ("1/(1+g)", lambda y: 1 / (1 + y)), ("g^2", lambda y: y * y), ("log(1+g)", lambda y: mp.log(1 + y))):
    print("share of set1 in", nm, mp.nstr(sh(f), 12)); res["E_share_" + nm] = float(sh(f))
print("det(1+M) set1:", mp.nstr(mp.fprod([1 + y for y in r1]), 12), " set2:", mp.nstr(mp.fprod([1 + y for y in r2]), 12))
json.dump(res, open("<local-path>", "w"), indent=1, default=str)
