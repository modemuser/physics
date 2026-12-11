import os, sys, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from collections import Counter, defaultdict
from fractions import Fraction as Fr
import sympy as sp
import parta
rows, ok = parta.main()
print("A1. exact decomposition (residual identically 0) on all 240 roots:", ok)
print("   Parseval residual exactly 0 on all:", all(r['parseval'] == 0 for r in rows))
print("   a_{5,2}^2 is the Galois conjugate of a_{5,1}^2 on all:",
      all(sp.expand(r['a52sq'] - r['a51sq'].subs(sp.sqrt(5), -sp.sqrt(5))) == 0 for r in rows))
# CRY-1235 form root by root
print("   CRY-1235 form f^2/900+|P2a|^2/2+|P3a|^2/3+|P5a|^2/5 == mean g^2 root by root:", all(r['form1235'] == r['ms'] for r in rows))
print("   a_2^2 == |P2 a|^2/2:", all(r['a2sq'] == r['n2'] / 2 for r in rows),
      "| a_3^2/2 == |P3 a|^2/3:", all(r['a3sq'] / 2 == r['n3'] / 3 for r in rows),
      "| (a51^2+a52^2)/2 == |P5 a|^2/5:", all(sp.nsimplify((r['a51sq'] + r['a52sq']) / 2 - sp.Rational(r['n5'].numerator, r['n5'].denominator) / 5) == 0 for r in rows))
# pure roots
def pure(r):
    z2 = r['a2'] == 0; z3 = r['a3sq'] == 0; z5 = (r['a51sq'] == 0 and r['a52sq'] == 0); z1 = r['f'] == 0
    return (not z1, not z2, not z3, not z5)
cnt = Counter(pure(r) for r in rows)
print("A1b. support (steady, ring2, ring3, ring5) -> number of roots")
for k, v in sorted(cnt.items(), reverse=True):
    print("   ", k, v)
cl = defaultdict(list)
for r in rows: cl[(r['E'], r['Q'])].append(r)
print("A1c. table by class of counts: distinct (f, a2^2, a3^2, a51^2, a52^2) and multiplicity; kinds in tick's frame")
for (E_, Q_), L in sorted(cl.items()):
    print(f"  class (E,Q)=({E_},{Q_}), {len(L)} roots, kinds(tick frame)={dict(Counter(r['kind'] for r in L))}")
    d = Counter((r['f'], str(r['a2sq']), str(r['a3sq']), str(r['a51sq']), str(r['a52sq'])) for r in L)
    for k, v in sorted(d.items()):
        print("      f=%3d a2^2=%s a3^2=%s a51^2=%s a52^2=%s  x%d" % (*k, v))
print("A1d. by kind (tick's frame): (f, ring support) summary")
bk = defaultdict(list)
for r in rows: bk[r['kind']].append(r)
for k, L in sorted(bk.items()):
    print("  ", k, len(L), "f in", sorted(set(r['f'] for r in L)), "supports", dict(Counter(pure(r) for r in L)))
# phases of pure/representative
print("A1e. examples with phases (radians): root class, f, a2, a3, c3, a51, c51, a52, c52")
seen = set()
for r in rows:
    key = (r['E'], r['Q'], abs(r['f']))
    if key in seen: continue
    seen.add(key)
    import math
    print(f"   class {key[:2]} |f|={key[2]} root {r['root']} f={r['f']} a2={r['a2']} a3={math.sqrt(r['a3sq']):.6f} c3={r['c3']:.6f} "
          f"a51={float(sp.sqrt(r['a51sq'])):.6f} c51={r['c51']:.6f} a52={float(sp.sqrt(r['a52sq'])):.6f} c52={r['c52']:.6f}")
print("   exact: a3^2, a51^2 for those:")
seen = set()
for r in rows:
    key = (r['E'], r['Q'], abs(r['f']))
    if key in seen: continue
    seen.add(key)
    print("     ", key, "a2^2=", r['a2sq'], "a3^2=", r['a3sq'], "a51^2=", r['a51sq'], "a52^2=", r['a52sq'], "Re z51=", r['re51'], "ms=", r['ms'])
# classes: all-roots sum of ms
print("   mean over 240 roots of ms =", sum(r['ms'] for r in rows) / 240)
# energies by ring share (root-weighted), compare CRY-1379 (1.7, 25, 33.3, 40 percent of weight L x power)
E1 = sum(Fr(r['f'] ** 2, 900) for r in rows); E2 = sum(r['a2sq'] for r in rows); E3 = sum(r['a3sq'] / 2 for r in rows)
E5 = sum(sp.nsimplify((r['a51sq'] + r['a52sq']) / 2) for r in rows)
print("   per-root-weighted energies: steady, 2, 3, 5 (sum over 240 roots of mean-square parts):", E1, E2, E3, E5, " sum/240 =", (sp.Rational(E1.numerator, E1.denominator) + sp.Rational(E2.numerator, E2.denominator) + sp.Rational(E3.numerator, E3.denominator) + E5) / 240)
tot = float(sp.Rational(E1.numerator, E1.denominator) + sp.Rational(E2.numerator, E2.denominator) + sp.Rational(E3.numerator, E3.denominator) + E5)
print("   shares of the energy: %.4f %.4f %.4f %.4f" % (float(E1) / tot, float(E2) / tot, float(E3) / tot, float(E5) / tot))
