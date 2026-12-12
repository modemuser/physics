"""Run 2308: drift by family (leptons, quarks, baryons, a meson, hydrogen) and the hydrogen walk."""
import itertools, random
import numpy as np
from physics import observer as OB, tick as TK
from physics.e8 import ROOTS
from physics.labels import old_label as O
lab = {r: O(r) for r in ROOTS}
def K(k, g): return [r for r in ROOTS if lab[r].kind == k and lab[r].generation == g]
def neg(r): return tuple(-x for x in r)
f = {r: OB.read_root(r).f for r in ROOTS}
def baryons(a, b, c, g):
    A, B_, C = K(a, g), K(b, g), K(c, g); out = set()
    for x, y, z in itertools.product(A, B_, C):
        if len({x, y, z}) == 3 and len({lab[x].colour, lab[y].colour, lab[z].colour}) == 3: out.add(f[x] + f[y] + f[z])
    return sorted(out)
print('family | e nu e^c nu^c | u (3 colours) d | uud udd | pi+ (u + anti-d, same colour) | hydrogen uud+e')
for g in (1, 2, 3, 4):
    lep = [f[K(k, g)[0]] for k in ('e', 'nu', 'e^c', 'nu^c')]
    u = sorted(f[r] for r in K('u', g)); d = sorted(f[r] for r in K('d', g))
    pi = sorted({f[x] - f[y] for x in K('u', g) for y in K('d', g) if lab[x].colour == lab[y].colour})
    H = sorted({F + f[K('e', g)[0]] for F in baryons('u', 'u', 'd', g)})
    print(f'  {g}    | {lep} | u {u} d {d} | {baryons("u","u","d",g)} {baryons("u","d","d",g)} | {pi} | {H}')
# the hydrogen walk, family 1: the body's E9 stack level tick by tick
e1 = K('e', 1)[0]
p = next([x, y, z] for x, y in itertools.combinations(K('u', 1), 2) for z in K('d', 1) if len({lab[x].colour, lab[y].colour, lab[z].colour}) == 3)
body = p + [e1]
T = 30 * 40
lev = np.array([sum(TK.stack_level_after(r, t) for r in body) for t in range(0, T, 1)])
F = sum(f[r] for r in body)
resid = lev + F * np.arange(T) / 30
print(f'hydrogen (family 1): F = {F}; level after 40 days {lev[-1]}; drift removed: range {resid.min():.2f} .. {resid.max():.2f} (bounded: no spreading)')
for lag in (1, 10, 30, 300, 900):
    print(f'   mean square of (level(t+lag) - level(t) + F lag/30) over t: lag {lag:4d}: {np.mean((resid[lag:] - resid[:-lag]) ** 2):.3f}')
# a Brownian version: each day the electron is read in a copy drawn at random (1..4), the quarks too
rng = random.Random(1)
def copy_drift(kind, g): return f[K(kind, g)[0]] if kind in ('e', 'nu') else None
ef = {g: f[K('e', g)[0]] for g in (1, 2, 3, 4)}
print('electron drift by copy:', ef)
walks = []
for _ in range(2000):
    x = 0; path = []
    for day in range(200):
        x -= ef[rng.randint(1, 4)]; path.append(x)
    walks.append(path)
W = np.array(walks, float); m = W.mean(0); v = W.var(0)
print(f'electron with its copy drawn each day: mean drift {m[-1]/200:+.3f} a day; variance after 10, 50, 200 days: {v[9]:.1f}, {v[49]:.1f}, {v[199]:.1f} (ratio to days: {v[9]/10:.3f}, {v[49]/50:.3f}, {v[199]/200:.3f})')
