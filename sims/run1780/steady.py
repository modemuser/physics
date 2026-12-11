"""Run 1780 part C (3), (4): the steady count on E8's roots with sources on one sector's members, exact rationals.

Balance (the analogue of CRY-826's 'a count is the mean of its neighbours plus a source'): on the graph of roots
that meet (pair to -1, so a + b is a root; 56 neighbours each),
    c(a) = (1/56) sum_{b ~ a} c(b) + s(a) - mean(s),
solved with mean(c) = 0 (the excess, as gravity's U is the excess of steady counts). Exact over QQ.
Sources: the members of sector X (left and its partner, every colour) in M+ of copies 1, 2, 3 (and, variant, 4).
Output steady_output.txt, steady.json.
"""
import json, sys
from fractions import Fraction as Fr
from sympy.polys.matrices import DomainMatrix
from sympy import QQ
from base import *
out = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s); sys.stdout.flush(); out.append(s)

R = list(roots); idx = {v: i for i, v in enumerate(R)}; N = len(R)
nb = [[idx[b] for b in R if pair8(a, b) == -1] for a in R]
assert all(len(x) == 56 for x in nb)
rows = []
for i in range(N):
    row = [QQ(0)]*N
    row[i] += QQ(1)
    for j in nb[i]: row[j] -= QQ(1, 56)
    for j in range(N): row[j] += QQ(1, N)      # fixes the mean to nought (the constant is the kernel)
    rows.append(row)
Mx = DomainMatrix(rows, (N, N), QQ)
say("matrix built; rank", Mx.rank())

def steady(src_roots):
    s = [QQ(0)]*N
    for v in src_roots: s[idx[v]] += QQ(1)
    m = sum(s)/N
    b = DomainMatrix([[x - m] for x in s], (N, 1), QQ)
    c = Mx.lu_solve(b)
    return [c[i, 0].element for i in range(N)]

res = {}
for X in ('u', 'd', 'e', 'nu'):
    for copies in ((1, 2, 3), (1, 2, 3, 4)):
        src = [v for v in Mp if SECTOR[name(v)] == X and copy_of(v) in copies]
        c = steady(src)
        tri = {sd: (c[idx[SIDE_ROOT[X][sd]]], c[idx[neg(SIDE_ROOT[X][sd])]]) for sd in SIDES}
        four = {sd: (c[idx[SIDE_ROOT[X][sd]]], c[idx[neg(SIDE_ROOT[X][sd])]]) for sd in [(1, 4), (2, 4), (3, 4)]}
        # also the amount on the other sector's triangle roots (e.g. down roots with an up source)
        other = {'u': 'd', 'd': 'u', 'e': 'nu', 'nu': 'e'}[X]
        tri_o = {sd: c[idx[SIDE_ROOT[other][sd]]] for sd in SIDES}
        say(f"source {X} on copies {copies} ({len(src)} roots): on X's own triangle roots (root, its opposite):"
            f" {[(str(a), str(b)) for a, b in tri.values()]}")
        say(f"     on X's roots to the fourth: {[(str(a), str(b)) for a, b in four.values()]};"
            f" on the {other} triangle's roots: {[str(a) for a in tri_o.values()]}")
        say(f"     equal on the three sides: {len(set(tri.values())) == 1}")
        res[f"{X} {copies}"] = dict(tri=[[str(a), str(b)] for a, b in tri.values()], four=[[str(a), str(b)] for a, b in four.values()],
                                    other=[str(a) for a in tri_o.values()])
# one-copy source, for contrast (singles out one copy: run 1778 excluded it, here only the amounts)
c = steady([v for v in Mp if SECTOR[name(v)] == 'u' and copy_of(v) == 1])
say("contrast, u source on copy 1 only: amounts on u sides (12),(13),(23):", [str(c[idx[SIDE_ROOT['u'][sd]]]) for sd in SIDES])
json.dump(res, open('<local-path>', 'w'), indent=1)
open('<local-path>', 'w').write("\n".join(out) + "\n")
