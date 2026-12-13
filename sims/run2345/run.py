"""run2345: carriers of the nuclear force on the tick's modem parts, and the phase per tick of each."""
from fractions import Fraction as F
import numpy as np
from physics import e8
from physics.machine.tick import tick_matrix, day_vector
from physics.modem import modulation as mod
from physics.nuclei.force import exchange as nf
from physics.nuclei import census as ln

W = tick_matrix()
b = day_vector()
o = ln.nucleus_objects()
places, prot, neut, c = o["places"], o["protons"], o["neutrons"], tuple(o["changer"])
H = nf.nucleon_number_direction()

def bright(v):
    fv = tuple(F(x) for x in v)
    return {d: mod.norm(mod.piece(fv, d)) for d in (1, 2, 3, 5)}

def act(v, k=1):
    x = np.array(v, dtype=np.int64)
    for _ in range(k):
        x = W @ x
    return tuple(int(t) for t in x)

print("W acts on root coordinates as a matrix:", W.shape, " b =", b, " <b,b> =", e8.inner(b, b))
print("H =", H, "<H,H> =", e8.inner(H, H), " W H == H:", act(H) == H, " <H,b> =", e8.inner(H, b))
print("brightness of H:", bright(H))
print("changer c =", c, " W c == -c:", act(c) == tuple(-x for x in c), " brightness:", bright(c))
print("places brightness:", [bright(h) for h in places])
pr = nf.passing_roots()
print("passing roots: keep kind", len(pr["keep_kind"]), " change kind", len(pr["change_kind"]))
seen = {}
for v in pr["keep_kind"]:
    key = tuple(sorted(bright(v).items()))
    seen.setdefault(key, []).append(v)
for k, vs in seen.items():
    print("  mover brightness", dict(k), "count", len(vs), " period", mod.period(vs[0]))
for v in pr["change_kind"]:
    print("  kind-changer brightness", bright(v), " period", mod.period(v))
# nucleon number vs hypercharge on all roots
f = lambda r: e8.inner(r, b)
nn = lambda r: F(e8.inner(r, H), 3)
ratios = {}
for r in e8.ROOTS:
    if f(r) != 0:
        ratios.setdefault(nn(r) / F(f(r)), 0)
        ratios[nn(r) / F(f(r))] += 1
print("nucleon number / f over roots with f != 0:", ratios)
print("nucleon roots: f =", sorted({f(r) for r in prot + neut}), " nn =", sorted({nn(r) for r in prot + neut}))
# planes of the five-carrier: angles
ev = np.linalg.eigvals(W.astype(float))
ang = sorted({round(abs(np.angle(z)) / (2 * np.pi) * 30, 6) for z in ev})
print("tick eigen-angles in units of 2pi/30:", ang)
# split of a mover over the two planes of the five-carrier
P5 = np.array(mod.projector(5), dtype=float)
def plane_split(v):
    x = np.array(v, float)
    out = {}
    for j in (1, 2):
        Pj = np.real(sum(np.cos(2*np.pi*j*t/5) * np.linalg.matrix_power(W.astype(float), 6*t) for t in range(5))) * 2/5
        y = Pj @ (P5 @ x)
        out[j] = float(e8_inner_f(y, y))
    return out
G = np.array(e8.CARTAN if hasattr(e8, "CARTAN") else np.eye(8), float)
def e8_inner_f(x, y):
    return x @ G @ y
for k, vs in seen.items():
    print("  mover plane split (k=1: 2pi/5, k=2: 4pi/5):", plane_split(vs[0]))

# check 2: every mover's plane split, by ring step; nucleon number on roots with f = 0
from collections import Counter
splits = Counter((round(plane_split(v)[1], 6), round(plane_split(v)[2], 6)) for v in pr["keep_kind"])
print("check 2: mover plane splits over all 20:", dict(splits), " 1 -+ 1/sqrt5 =", 1 - 5**-0.5, 1 + 5**-0.5)
print("check 2: nucleon number on the", sum(1 for r in e8.ROOTS if f(r) == 0), "roots with f = 0:",
      Counter(nn(r) for r in e8.ROOTS if f(r) == 0))
lep = [r for r in e8.ROOTS if f(r) != 0 and r not in prot + neut and abs(f(r)) == 3]
print("check 2: other roots with f = -3 or +3 (nucleon number -+1, not nucleons):", len(lep))
