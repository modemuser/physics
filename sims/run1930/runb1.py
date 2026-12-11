import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
import sympy as sp
# A2: check analytic level, exact amplitude table
maxerr = 0
for r in e8.ROOTS:
    f, comps, g = components(r)
    nbar, rp = ripple_params(f, comps)
    n = level_path(r, 90)
    for t in range(91):
        v = -(f / 30) * t + nbar + sum(B * np.cos(w * t + psi) for _, B, w, psi, A, c in rp)
        maxerr = max(maxerr, abs(v - n[t]))
        assert n[t] == tick.level_after(r, t) if t % 17 == 0 else True
print("A2. analytic level -(f/30)t + nbar + sum B_j cos(w_j t + psi_j) vs level_after, all 240 roots, 91 ticks: max error %.2e" % maxerr)
print("   B_2 = a_2/2, B_3 = a_3/sqrt3, B_5k = a_5k/(2 sin(pi k/5)): B_51^2 = a_51^2 (5+sqrt5)/10, B_52^2 = a_52^2 (5-sqrt5)/10")
s5 = sp.sqrt(5)
print("   exact squared ripple amplitudes of the level, per type (steady slope -f/30):")
rows, ok = parta.main()
seen = set()
for r in rows:
    key = (r['E'], r['Q'], abs(r['f']))
    if key in seen: continue
    seen.add(key)
    B2 = r['a2sq'] / 4; B3 = r['a3sq'] / 3
    B51 = sp.nsimplify(sp.expand(r['a51sq'] * (5 + s5) / 10)); B52 = sp.nsimplify(sp.expand(r['a52sq'] * (5 - s5) / 10))
    print("     type (E,Q,|f|)=%s  slope=%s  B2^2=%s B3^2=%s B51^2=%s B52^2=%s   mean sq of ripple=%s" % (key, Fr(-abs(r['f']), 30), B2, B3, sp.simplify(B51), sp.simplify(B52), sp.simplify(sp.Rational(B2.numerator, B2.denominator) / 2 + sp.Rational(B3.numerator, B3.denominator) / 2 + (B51 + B52) / 2)))
# ranges of the level over a day, f=0 roots
print("   level n(t) over t=0..29, f = 0 roots: the set of values by class")
from collections import defaultdict
S = defaultdict(set)
for r in e8.ROOTS:
    if tick.day_sum(r) == 0:
        S[tick.counts(r)] |= set(level_path(r, 30)[:30])
for k, v in S.items(): print("     class", k, "levels", sorted(v))
