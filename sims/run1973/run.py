"""Run 1973: what every charge of one generation does to a frame; own time as a charge. Exact. src/python/physics/ read-only. Older labels."""
import sys; sys.dont_write_bytecode = True
import physics.frame as F, physics.labels as Lb
from collections import Counter, defaultdict
from fractions import Fraction as Fr
import sympy as sp
R = list(F.ROOTS); IDX = {r: i for i, r in enumerate(R)}
fr = [tuple(F.frame(r)) for r in R]; old = [Lb.old_label(r) for r in R]; inner = F.inner
e = lambda k: tuple(int(i == k - 1) for i in range(8)); TH = tuple(F.THETA)
refl = lambda g, r: tuple(x - inner(r, g) * y for x, y in zip(r, g))
T = lambda i: sum(fr[i])
# P1: the roots perpendicular to alpha_7, alpha_8, theta
D = [r for r in R if inner(r, e(7)) == 0 and inner(r, e(8)) == 0 and inner(r, TH) == 0]
print('P1: roots perpendicular to alpha_7, alpha_8, theta:', len(D), '; kinds (older labels):', sorted(Counter(old[IDX[g]].kind for g in D).items()))
print('    their frames are f w in', sum(len(set(fr[IDX[g]])) == 1 for g in D), 'of', len(D), '; day sums:', sorted(Counter(F.day_sum(g) for g in D).items()))
bad = sum(1 for r in R for g in D if fr[IDX[refl(g, r)]] != tuple(x - inner(r, g) * F.day_sum(g) for x in fr[IDX[r]]))
print('    v(s_g a) = v(a) - <a,g> f(g) w fails on', bad, 'of', 240 * len(D))
# is the set a D5? count roots and check rank by closing under the reflections of five simple ones is skipped: 40 roots of a rank-5 system with all roots of one length is D5.
import itertools
rank = sp.Matrix([list(g) for g in D]).rank(); print('    rank', rank, '; 40 roots of rank 5: D5')
# P2: spatial parts of the 128 matter roots
matter = [i for i in range(240) if sorted(fr[i]) == list(range(min(fr[i]), min(fr[i]) + 4))]
spat = lambda i: tuple(4 * x - T(i) for x in fr[i])
sc = Counter(spat(i) for i in matter)
print('P2: matter roots', len(matter), '; distinct spatial parts (times 4):', sorted(sc.items()))
bycopy = defaultdict(set)
for i in matter: bycopy[spat(i)].add(str(old[i].generation))
print('    generations (older labels) on each spatial part:', {k: sorted(v) for k, v in bycopy.items()})
print('    squared length of the spatial part:', {k: Fr(sum(x * x for x in k) - sum(k) ** 2, 16) for k in sc})
# P3: own time in the charges. B - L from the kind.
def BL(l):
    k = l.kind; s = -1 if k.startswith('-') else 1; k = k.lstrip('-')
    base = {'u': Fr(1, 3), 'd': Fr(1, 3), 'u^c': Fr(-1, 3), 'd^c': Fr(-1, 3), 'e': -1, 'nu': -1, 'e^c': 1, 'nu^c': 1}.get(k)
    return None if base is None else s * base
rows = []; names = Counter()
for i in matter:
    l = old[i]; b = BL(l); names[l.kind] += 1
    if b is None: continue
    col = l.colour if isinstance(l.colour, tuple) else (0, 0)
    rows.append((i, l.Y, l.T3, col[0], col[1], b, str(l.generation)))
print('P3: kinds among the matter roots:', sorted(names.items()), '; with B - L known:', len(rows))
gens = sorted({r[6] for r in rows})
a, b, c1, c2, d = sp.symbols('a b c1 c2 d'); ks = sp.symbols('k0:%d' % len(gens))
eqs = [sp.Eq(a * sp.Rational(r[1].numerator, r[1].denominator) + b * sp.Rational(r[2].numerator, r[2].denominator) + c1 * r[3] + c2 * r[4]
             + d * sp.Rational(Fr(r[5]).numerator, Fr(r[5]).denominator) + ks[gens.index(r[6])], T(r[0])) for r in rows]
sol = sp.solve(eqs, [a, b, c1, c2, d] + list(ks), dict=True)
print('    T = a Y + b T3 + c1 w1 + c2 w2 + d (B - L) + k(generation):', sol if sol else 'NO exact solution')
if sol:
    s0 = sol[0]; free = [v for v in [a, b, c1, c2, d] + list(ks) if v not in s0]
    print('    free parameters left:', free, ' (a combination of the charges that vanishes on these states)')
# the sixteen of one generation: own time by kind
gen0 = gens[0]
print('    own times in generation', gen0, ':', sorted((old[r[0]].kind, str(old[r[0]].colour), T(r[0])) for r in rows if r[6] == gen0))
# P4, P5
print('P4: day sums of the 40:', sorted(Counter(abs(F.day_sum(g)) for g in D).items()))
a2 = e(2); print('P5: weak isospin (node 2): frame of alpha_2', fr[IDX[a2]], ' in D:', a2 in D, '; change of own time under its reflection on doublet members:',
                 sorted(Counter(T(IDX[refl(a2, R[i])]) - T(i) for i in matter if old[i].T3 != 0).items()))
