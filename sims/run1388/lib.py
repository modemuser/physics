"""Shared helpers for run 1385 (exact; integers and fractions)."""
import sys, itertools
sys.path.insert(0, "<local-path>")
from fractions import Fraction as F
from collections import Counter, defaultdict
import numpy as np
from tower import e8, stack, standard_model as S, charges

R = e8.ROOTS
RI = e8.INDEX
RS = set(R)
M = S.build()
ROWS = M["rows"]
C8 = np.array(e8.CARTAN, dtype=np.int64)
RM = np.array(R, dtype=np.int64)
G = RM @ C8 @ RM.T            # pairings of the 240 roots
LAB = S.LAB
COPYNO = {t: k + 1 for k, t in enumerate(LAB)}


def add(*vs):
    return tuple(int(sum(c)) for c in zip(*vs))


def sq(x):
    return e8.pair(x, x)


def pr(x, y):
    return e8.pair(x, y)


def Q(x):
    return charges.electric(x)


def colw(x):
    return charges.colour(x)


def rname(i):
    r = ROWS[i]
    if r["mem"] and r["ck"]:
        t = tuple(r["cp"])
        base = r["mem"] if r["ck"] == "sixteen" else r["mem"] + "~"
        cp = str(COPYNO[t]) if t in COPYNO else "-%d" % COPYNO[tuple(-a for a in t)]
        c = ""
        if r["col"]:
            c = "[" + {"first":"1","second":"2","third":"3"}[r["col"].split()[0]] + ("a" if "anti" in r["col"] else "c") + "]"
        return "%s%s@%s" % (base, c, cp)
    return "%s(Q%s)#%d" % (r["g"], r["Q"], i)


def copy_of(i):
    t = ROWS[i]["cp"]
    return tuple(t) if t else None


# ---- quarks of one copy
def quark_roots(k, mem, colour_idx=None, kind="sixteen"):
    out = []
    for i, r in enumerate(ROWS):
        if r["ck"] == kind and r["mem"] == mem and tuple(r["cp"]) == LAB[k]:
            out.append(i)
    return out


def colour_of_root(i):
    c = ROWS[i]["col"]
    return c


# sums over splitting
N2 = defaultdict(list)
for a in range(240):
    for b in range(a, 240):
        N2[add(R[a], R[b])].append((a, b))


def splits2(x):
    return N2.get(tuple(x), [])


def splits3(x):
    out = set()
    for c in range(240):
        y = tuple(a - b for a, b in zip(x, R[c]))
        for (a, b) in N2.get(y, []):
            out.add(tuple(sorted((a, b, c))))
    return sorted(out)


def splits4(x):
    out = set()
    for s, lst in N2.items():
        y = tuple(a - b for a, b in zip(x, s))
        l2 = N2.get(y)
        if l2:
            for p in lst:
                for q in l2:
                    out.add(tuple(sorted(p + q)))
    return sorted(out)


def divisors(m):
    return [d for d in range(1, m + 1) if m % d == 0]


def placements(s):
    """(level, frame) with level >= 0, level * frame = (s-2)/2 (web roots with E8 part of square s)."""
    m = (s - 2) // 2
    if s == 2:
        return "level 0 at any frame; any level at frame 0"
    if s == 0:
        return [(1, -1)]
    return [(l, m // l) for l in divisors(m)]


def cpl(i):
    """copy label of a root: 1..4 for a sixteen's copy, -1..-4 for its mirror, '-' for none"""
    t = copy_of(i)
    if t is None:
        return "-"
    return str(COPYNO[t]) if t in COPYNO else "-%d" % COPYNO[tuple(-a for a in t)]
