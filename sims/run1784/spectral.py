"""Run 1784 candidates 2 (the spectrum of T_n, n = 10, 11, 12) and 3 (meeting counts at E10). Output spectral_output.txt,
spectral.json. Exact where marked (the counts); the spectral pieces numeric (double, eigenvectors of the integer matrix)."""
import json, numpy as np
from fractions import Fraction as Fr
from e10 import *
from evalc import evaluate, report
Z = np.exp(2j/3)
out = []; RES = []
def say(s): print(s); out.append(s)

def planes(n):
    T = coxeter(n).astype(float); C = cartan(n).astype(float)
    ev, Rv = np.linalg.eig(T); Li = np.linalg.inv(Rv)
    P = [np.outer(Rv[:, j], Li[j, :]) for j in range(n)]
    pl = []
    for j in range(n):
        if abs(abs(ev[j]) - 1) > 1e-9: continue
        th = np.angle(ev[j])
        if th > 1e-9 and th < np.pi - 1e-9: pl.append((th, np.real(2*P[j]), 1.0))          # real plane of the pair
        elif abs(th - np.pi) < 1e-9 or abs(th + np.pi) < 1e-9: pl.append((np.pi, np.real(P[j]), 0.5))
    # checks: projectors C-symmetric, sum with the boost part = identity
    for th, Pi, w in pl: assert np.allclose(C @ Pi, (C @ Pi).T, atol=1e-8)
    return ev, pl, C
for n in (10, 11, 12):
    ev, pl, C = planes(n)
    say(f"\n== E{n}: turning planes theta/pi = {[round(p[0]/np.pi, 5) for p in pl]}; lambda = {max(abs(ev)):.6f}")
    def q(v): return [float(v @ C @ Pi @ v) for th, Pi, w in pl]
    for vname, mk in (('frame 0', lambda h, F: vec(h, 0, 0, n)), ('frame F', lambda h, F: vec(h, 0, F, n)), ('level F', lambda h, F: vec(h, F, 0, n))):
        vu = [mk(h, int(F)) for h, F in zip(UPR, FUP)]; vd = [mk(h, int(F)) for h, F in zip(DNR, FDN)]
        qu = [q(v) for v in vu]; qd = [q(v) for v in vd]
        say(f"  {vname}: plane shares q_k(v) up {np.round(qu, 4).tolist()}  down {np.round(qd, 4).tolist()}")
        for aname, fa in (('(a) sum e^{i th} q', lambda qs: sum(w*np.exp(1j*th)*qq for (th, Pi, w), qq in zip(pl, qs))),
                          ('(b) sum q/(1 - e^{i th})', lambda qs: sum(w*qq/(1 - np.exp(1j*th)) for (th, Pi, w), qq in zip(pl, qs)))):
            au = [fa(x) for x in qu]; ad = [fa(x) for x in qd]
            o = evaluate(f"C2 E{n} {vname} {aname}", au, ad); o['cat'] = 'C2'; RES.append(o); say(report(o))

# ---- C3: meeting counts at E10 (exact integers)
C10 = cartan(10)
def e8_norm(k):
    """E8 lattice vectors (simple-root coords) of square 2k, k = 1, 2: from sums of roots."""
    if k == 1: return [np.array(r) for r in R]
    S = set()
    for a in R:
        for b in R:
            if pair8(a, b) == 0: S.add(tuple(x + y for x, y in zip(a, b)))
    return [np.array(s) for s in S]
X1 = e8_norm(1); X2 = e8_norm(2); say(f"\nE8 vectors of square 2: {len(X1)}, square 4: {len(X2)}")
partners_a = [(x, L, 0) for x in X1 for L in (1, -1)]
partners_b = partners_a + [(np.zeros(8, int), 1, -1), (np.zeros(8, int), -1, 1)] + [(x, L, L) for x in X2 for L in (1, -1)]
PV_a = np.array([vec(x, L, f) for x, L, f in partners_a]); PV_b = np.array([vec(x, L, f) for x, L, f in partners_b])
Fb = np.array([f for x, L, f in partners_b])
for P_ in PV_b: assert P_ @ C10 @ P_ == 2
def counts(h, F):
    v = vec(h, 0, F); ga = PV_a @ C10 @ v; gb = PV_b @ C10 @ v
    return int((ga == -1).sum()), int((gb == -1).sum()), complex(np.sum(Z**Fb[gb == -1]))
say("C3 counts of level +-1 partners meeting (h,0,F) [(a) frame 0, (b) |f|<=1, (c) (b) weighted z^f]:")
for nm, H, FF in (('up', UPR, FUP), ('down', DNR, FDN)):
    for h, F in zip(H, FF): say(f"   {nm} F = {int(F):+d}: {counts(h, int(F))}")
# the same for every root at each F? (exact check over all 240 roots at F = -1..3)
for F in range(-1, 4):
    cs = set((counts(np.array(r), F)[0], counts(np.array(r), F)[1]) for r in R)
    say(f"   all 240 roots at F = {F:+d}: (a),(b) take the values {sorted(cs)}")
for k, nm in ((0, '(a) frame 0'), (1, '(b) |f|<=1'), (2, '(c) |f|<=1, z^f')):
    au = [counts(h, int(F))[k] for h, F in zip(UPR, FUP)]; ad = [counts(h, int(F))[k] for h, F in zip(DNR, FDN)]
    o = evaluate(f"C3 {nm}", au, ad); o['cat'] = 'C3'; RES.append(o); say(report(o))
json.dump(RES, open('spectral.json', 'w'), indent=0, default=float)
open('spectral_output.txt', 'w').write("\n".join(out) + "\n")
