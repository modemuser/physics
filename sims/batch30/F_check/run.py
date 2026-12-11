import sys
sys.dont_write_bytecode = True
import os
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
sys.path.insert(0, ROOT)

from collections import Counter
from fractions import Fraction as Fr
import physics.frame as F
import physics.labels as Lb

R = list(F.ROOTS)
fr = [tuple(F.frame(r)) for r in R]
old = [Lb.old_label(r) for r in R]
T = lambda f: sum(f)
m2 = lambda f: sum(f)**2 - sum(x*x for x in f)

print("=== F1 ===")
one_link = []
for i, fa in enumerate(fr):
    for j, fb in enumerate(fr):
        diffs = [(k, fa[k] - fb[k]) for k in range(4) if fa[k] != fb[k]]
        if len(diffs) == 1:
            one_link.append((i, j, diffs[0][0], diffs[0][1]))
print("608 one-link:", len(one_link), Counter(d[3] for d in one_link))
tl_shed = [d for d in one_link if m2(fr[d[0]]) > 0 and m2(fr[d[1]]) > 0 and m2(fr[d[1]]) < m2(fr[d[0]])]
print("144 tl shed:", len(tl_shed), Counter(d[2] for d in tl_shed))
t6_to_t2 = [d for d in one_link if abs(T(fr[d[0]])) == 6 and m2(fr[d[0]]) == 22 and abs(T(fr[d[1]])) == 2 and m2(fr[d[1]]) == -2]
print("64 |T|=6 -> |T|=2:", len(t6_to_t2), Counter(d[2] for d in t6_to_t2), Counter((T(fr[d[0]]), T(fr[d[1]]), d[3]) for d in t6_to_t2))

print("\n=== F2 ===")
ladder = [i for i, r in enumerate(R) if r[5] % 2 != 0]
print("ladder count:", len(ladder))
print("abs T counts:", sorted(Counter(abs(T(fr[i])) for i in ladder).items()))
print("signed T counts:", sorted(Counter(T(fr[i]) for i in ladder).items()))
print("m2 on ladder:", sorted(Counter(m2(fr[i]) for i in ladder).items()))
all_m2 = sorted(Counter(m2(f) for f in fr).items())
print("all 240 m2 values count:", len(all_m2), all_m2)
print("tl/sl/0:", sum(v for k, v in all_m2 if k > 0), sum(v for k, v in all_m2 if k < 0), sum(v for k, v in all_m2 if k == 0))

print("\n=== F3 ===")
def BL(l):
    k = l.kind; s = -1 if k.startswith('-') else 1; k = k.lstrip('-')
    base = {'u': Fr(1,3), 'd': Fr(1,3), 'u^c': Fr(-1,3), 'd^c': Fr(-1,3), 'e': -1, 'nu': -1, 'e^c': 1, 'nu^c': 1}.get(k)
    return s * base
bad_Y = bad_T3 = bad_BL = bad_w = 0
for i in ladder:
    r = R[i]; l = old[i]
    if 6 * r[4] - 5 * r[3] != int(6 * l.Y): bad_Y += 1
    if 2 * r[1] - r[3] != int(2 * l.T3): bad_T3 += 1
    if (2*r[0] - r[2], 2*r[2] - r[0] - r[3]) != (l.colour if isinstance(l.colour, tuple) else (0,0)): bad_w += 1
    if 3 * r[5] - 2 * r[3] != int(3 * BL(l)): bad_BL += 1
print("F3 mismatches Y, T3, w, BL:", bad_Y, bad_T3, bad_w, bad_BL)
# Print 9 witness roots spanning the 9 parameters
for k in range(9):
    pass

print("\n=== F4 ===")
spats = sorted(Counter(tuple(4*x - T(fr[i]) for x in fr[i]) for i in ladder).items())
print("spatial parts (8):", len(spats), spats)
# Express in x, y, z:
# s = c_x * (1,1,-1,-1) + c_y * (1,-1,1,-1) + c_z * (1,-1,-1,1)
# Note sum(s) = 0 so s = (a,b,c,d) has c_x = (a+b)/4, c_y = (a+c)/4, c_z = (a+d)/4!
for s, cnt in spats:
    cx, cy, cz = Fr(s[0]+s[1], 4), Fr(s[0]+s[2], 4), Fr(s[0]+s[3], 4)
    print(f"  s={s} -> (cx,cy,cz)=({cx},{cy},{cz}), 4*c=({4*cx},{4*cy},{4*cz})")

print("\n=== F6 ===")
def old_col_cls(p1, p3):
    if (p1, p3) == (0, 0): return 1
    if (p1, p3) in ((1,0), (-1,1), (0,-1)): return 3
    if (p1, p3) in ((-1,0), (1,-1), (0,1)): return -3
    return 8
q_by_cls = [i for i in ladder if old_col_cls(2*R[i][0]-R[i][2], 2*R[i][2]-R[i][0]-R[i][3]) == 3]
print("quarks by old_col_cls==3:", len(q_by_cls), Counter(old[i].kind for i in q_by_cls))
print("quarks by old_col_cls==-3:", Counter(old[i].kind for i in ladder if old_col_cls(2*R[i][0]-R[i][2], 2*R[i][2]-R[i][0]-R[i][3]) == -3))
# Also check one-generation u, d frames
for g in sorted({str(old[i].generation) for i in q_by_cls}):
    us = [fr[i] for i in q_by_cls if old[i].kind == 'u' and str(old[i].generation) == g]
    ds = [fr[i] for i in q_by_cls if old[i].kind == 'd' and str(old[i].generation) == g]
    print(f"  gen {g}: u={us}, d={ds}")
