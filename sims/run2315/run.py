"""Run 2315: which roots can stand. Unions of S^6 orbits among the Q = 0 colourless roots, checked against the
criteria in lab_notes.md."""
import itertools
from fractions import Fraction as Fr
import numpy as np
from physics import particles as P
from physics.e8 import INDEX, ROOTS
from physics.particles import feynman as F, masses as MS

ps = P.all_particles()
rootset = set(ROOTS)
add = lambda a, b: tuple(x + y for x, y in zip(a, b))
perm = F.tick_perm()
p6 = perm.copy()
for _ in range(5):
    p6 = perm[p6]
S = F.tick()

def orbit(r, pm):
    out, i = [r], pm[INDEX[r]]
    while ROOTS[i] != r:
        out.append(ROOTS[i]); i = pm[i]
    return out

def orbits(roots, pm):
    seen, out = set(), []
    for r in roots:
        if r not in seen:
            o = orbit(r, pm); seen |= set(o); out.append(o)
    return out

neutral = [p.root for p in ps if p.charge == 0 and p.colour == 0 * p.colour and p.name in ("L", "Lbar", "ring")]
neutral = [p.root for p in ps if p.charge == 0 and p.name in ("L", "Lbar", "ring")]
print("P1: Q = 0 colourless roots", len(neutral), {n: sum(P.particle(r).name == n for r in neutral) for n in ("L", "Lbar", "ring")})
O6 = orbits(neutral, p6)
print("    S^6 orbits:", [(P.particle(o[0]).name, len(o)) for o in O6])
full = orbits(neutral, perm)
print("P2: full-tick orbits from these roots:", [(len(o), sorted({P.particle(r).name + str(P.particle(r).charge) for r in o})) for o in full])
closed_full = [o for o in full if set(o) <= set(neutral)]
print("    full-tick orbits inside the 40:", len(closed_full))

# per orbit corner matrices with carried amplitudes, and their days
Mo = [F.standing_corners(o).astype(float) for o in O6]
Do = [MS.day(M).real for M in Mo]
sel = MS.select
e, Lm, Ln = sel(lambda p: p.name == "e"), sel(lambda p: p.name == "L" and p.charge == -1), sel(lambda p: p.name == "L" and p.charge == 0)
lep = sel(lambda p: (p.name == "L" and p.charge == -1) or p.name == "e")
d, Qd = sel(lambda p: p.name == "d"), sel(lambda p: p.name == "Q" and p.charge == Fr(-1, 3))
u, Qu = sel(lambda p: p.name == "u"), sel(lambda p: p.name == "Q" and p.charge == Fr(2, 3))
nuL = sel(lambda p: p.name == "L" and p.charge == 0)
ring = sel(lambda p: p.name == "ring")
gl, Wb, Xb = ([p.root for p in ps if p.name == n] for n in ("gluon", "W", "X"))

def massive(boson, U):
    return sum(any(add(b, h) in rootset for h in U) for b in boson)

rng = np.random.default_rng(1)
rows = []
for k in range(1, len(O6) + 1):
    for pick in itertools.combinations(range(len(O6)), k):
        U = [h for i in pick for h in O6[i]]
        inner = sum(add(a, b) in rootset for a, b in itertools.combinations(U, 2))
        a = rng.uniform(0.5, 2.0, len(O6))
        D = sum(a[i] * Do[i] for i in pick)
        D1 = sum(Do[i] for i in pick)
        sv = lambda R, C, DD=D: np.linalg.svd(MS.block(DD, R, C), compute_uv=False)
        rk = lambda s: int((s > 1e-8 * max(1, s.max())).sum())
        me, md = np.sort(sv(e, Lm, D1)), np.sort(sv(d, Qd, D1))
        rows.append(dict(pick=pick, names="+".join(f"{P.particle(O6[i][0]).name}{i}" for i in pick), n=len(U),
                         inner=inner, gluon=massive(gl, U), W=massive(Wb, U), X=massive(Xb, U),
                         lep15=rk(sv(lep, lep)), e5=rk(sv(e, Lm)), up=rk(sv(u, Qu)), down=rk(sv(d, Qd)),
                         nu=rk(sv(nuL, nuL)), nuring=rk(sv(ring, nuL)),
                         d_eq_e=bool(len(me) and np.allclose(md, np.sort(np.repeat(me, 3))))))
print(f"{'set':34s} n  inner gl W  X  lep15 e5 up15 dn15 nu nu-ring d=e")
for r in rows:
    print(f"{r['names']:34s} {r['n']:2d} {r['inner']:4d} {r['gluon']:2d} {r['W']:2d} {r['X']:2d} {r['lep15']:5d} {r['e5']:2d} {r['up']:4d} {r['down']:4d} {r['nu']:2d} {r['nuring']:4d}   {r['d_eq_e']}")
ok = [r for r in rows if r["inner"] == 0 and r["gluon"] == 0 and r["W"] > 0 and r["lep15"] == 15]
print("\nsets meeting 1-4:", [r["names"] for r in ok])
ok3 = [r for r in rows if r["inner"] == 0 and r["gluon"] == 0 and r["W"] > 0]
print("sets meeting 1-3:", [(r["names"], r["lep15"]) for r in ok3])
