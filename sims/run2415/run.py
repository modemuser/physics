"""Run 2415: hydrogen as its seesaw pair (p(k), e(l)) on even and odd ticks, and on the plate with 'fuse'."""
import itertools
from collections import Counter

import numpy as np

from physics import e8, spacetime as ST
from physics.machine import plate as E, tick
from physics.modem import modem as M
from physics.nuclei import seesaws as S

W = tick.tick_matrix(); C = tick.turn_of_four(); G = np.array(e8.CARTAN); th = np.array(e8.THETA)
Ws = [np.linalg.matrix_power(W, s) for s in range(30)]; Cs = [np.linalg.matrix_power(C, i) for i in range(4)]
SL = S.all_slots()
ROLE = {}
for i, k in enumerate(SL):
    for name, f in (("p", S.proton), ("n", S.neutron), ("e", S.electron), ("nu", S.neutrino)):
        ROLE[tuple(f(k))] = name
IDX = {tuple(r): i for i, r in enumerate(e8.ROOTS)}
pairs = [(k, l) for k in range(10) for l in range(10) if k != l]
kind = lambda k, l: "one index" if len(SL[k] & SL[l]) == 1 else "disjoint"


def point(a, s):
    return M.point([th @ G @ Ws[s % 30] @ Ci @ a for Ci in Cs])


print("A. the world: names and readings")
alt = Counter(); even = Counter(); odd = Counter(); two = Counter(); day = Counter()
for k, l in pairs:
    p, e = np.array(S.proton(SL[k])), np.array(S.electron(SL[l]))
    names = [(ROLE.get(tuple(int(x) for x in Ws[s] @ p)), ROLE.get(tuple(int(x) for x in Ws[s] @ e))) for s in range(30)]
    alt[(kind(k, l), all(nm == (("p", "e") if s % 2 == 0 else ("n", "nu")) for s, nm in enumerate(names)))] += 1
    pts = [point(p, s) + point(e, s) for s in range(30)]
    for s, x in enumerate(pts):
        (even if s % 2 == 0 else odd)[(kind(k, l), ST.point_reading(tuple(x))[0])] += 1
    for s in range(0, 30, 2):
        two[(kind(k, l), ST.point_reading(tuple(pts[s] + pts[s + 1]))[0])] += 1
    day[(kind(k, l), ST.point_reading(tuple(sum(pts)))[0])] += 1
print("alternates (p,e) / (n,nu) every tick:", dict(alt))
for name, c in (("even ticks", even), ("odd ticks", odd), ("even + odd", two), ("a day", day)):
    print(f"  {name:11s}", dict(sorted(c.items())))

print("B. the plate")
pure = Counter((kind(k, l), int(E.PURE[IDX[tuple(int(x) for x in np.array(S.proton(SL[k])) + np.array(S.electron(SL[l])))]]))
               if tuple(int(x) for x in np.array(S.proton(SL[k])) + np.array(S.electron(SL[l]))) in IDX else (kind(k, l), "no root")
               for k, l in pairs)
print("  the pair's sum, by its one wave (0: none):", dict(pure))
T = 600
for meet in (False, "fuse"):
    share = Counter(); fused = Counter(); far = Counter(); back = 0
    for k, l in pairs:
        pl = E.Plate(256, "ii"); pl.meet = meet
        pl.add([(128, 128), (128, 128)], [IDX[tuple(S.proton(SL[k]))], IDX[tuple(S.electron(SL[l]))]])
        c0, r0 = pl.c.copy(), pl.root.copy()
        together = 0
        for t in range(T):
            pl.step()
            q = pl.pixels()
            live = np.ones(2, bool) if pl.on is None else pl.on
            if live.all() and (q[0] == q[1]).all():
                together += 1
        share[(kind(k, l), together)] += 1
        d = np.abs(pl.places()[0] - pl.places()[1]).sum() if (pl.on is None or pl.on.all()) else 0
        far[(kind(k, l), "one" if d == 0 and pl.on is not None and not pl.on.all() else "apart" if d > 8 else "close")] += 1
        if meet == "fuse":
            fused[(kind(k, l), int((~pl.on).sum()), int(pl.off_t.max()))] += 1
            pl.unstep(T); back += bool((pl.c == c0).all() and (pl.root == r0).all() and pl.on.all())
    print(f"  meet={meet}: ticks on one pixel in {T}:", dict(sorted(share.items())))
    print(f"            far apart at the end:", dict(far))
    if meet == "fuse":
        print("            fused (kind, in the empty pixel, tick of fusion):", dict(fused), " a step back restores:", back, "of", len(pairs))
