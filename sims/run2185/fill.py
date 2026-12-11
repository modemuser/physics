"""run2185, items 2 and 3: filling of one-walker levels by two kinds, closures, ground-state J-parity, scored against
registry/data/iaea_ground_states.csv (column jp; IAEA LiveChart ground states, fetched by registry/data/fetch_levels.py).
Rule of filling (a put-in, the textbook's independent-particle rule): each kind fills the levels in order, 2j + 1 a level;
a filled level and every even number of one kind in a level counts J = 0; odd A: the odd walker's j and (-1)^l;
odd-odd: J in |j1 - j2| .. j1 + j2 with parity the product; 'forced' only when one J is left.
For N = Z odd-odd with both in the SAME level (T = 0 by the exchange of kinds): J odd.
"""
import sys, csv, os
sys.dont_write_bytecode = True
from fractions import Fraction as F
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(os.path.dirname(HERE))

ORDERS = {
    "net kernel, way V (computed order)": ["1s1/2", "2s1/2", "1p1/2", "1p3/2", "3s1/2", "2p1/2", "1d3/2", "2p3/2", "1d5/2"],
    "net kernel, way S (computed order)": ["1s1/2", "2s1/2", "1p3/2", "1p1/2", "3s1/2", "1d5/2", "2p3/2", "1d3/2", "2p1/2"],
    "p before the second s, way V sign":  ["1s1/2", "1p1/2", "1p3/2", "1d3/2", "2s1/2", "1d5/2"],
    "p before the second s, way S sign":  ["1s1/2", "1p3/2", "1p1/2", "1d5/2", "2s1/2", "1d3/2"],
}
LQ = dict(s=0, p=1, d=2)
def parse(o): return LQ[o[1]], F(int(o[2:].split("/")[0]), 2)
def last(order, n):
    """(level, number in it, capacity) of the last walker of n of one kind"""
    for o in order:
        l, j = parse(o); cap = int(2 * j + 1)
        if n <= cap: return o, n, cap
        n -= cap
    raise ValueError
def closures(order):
    out, t = [], 0
    for o in order:
        t += int(2 * parse(o)[1] + 1); out.append(t)
    return out
def predict(order, Z, N):
    oz, nz, cz = last(order, Z); on, nn, cn = last(order, N)
    lz, jz = parse(oz); ln, jn = parse(on)
    if Z % 2 == 0 and N % 2 == 0: return ["0+"], f"{oz}^{nz} {on}^{nn}"
    if Z % 2 == 1 and N % 2 == 0: return [f"{jz}{'+-'[lz % 2]}"], f"odd p in {oz}"
    if Z % 2 == 0 and N % 2 == 1: return [f"{jn}{'+-'[ln % 2]}"], f"odd n in {on}"
    par = "+-"[(lz + ln) % 2]
    Js = [abs(jz - jn) + k for k in range(int(jz + jn - abs(jz - jn)) + 1)]
    if oz == on and Z == N: Js = [J for J in Js if J % 2 == 1]
    return [f"{J}{par}" for J in Js], f"p in {oz}, n in {on}"

NUC = [("He", 2, 3), ("Li", 3, 3), ("Li", 3, 4), ("Be", 4, 5), ("B", 5, 5), ("B", 5, 6), ("C", 6, 6), ("C", 6, 7), ("N", 7, 7), ("N", 7, 8), ("O", 8, 8), ("O", 8, 9)]
meas = {}
for r in csv.DictReader(open(os.path.join(ROOT, "registry/data/iaea_ground_states.csv"))):
    meas[(int(r["z"]), int(r["n"]))] = (r["jp"], r["sn"], r["sp"])
print("measured J-parity: registry/data/iaea_ground_states.csv, column jp")
for name, order in ORDERS.items():
    cl = closures(order)
    print(f"\n== {name}: {' '.join(order)}\n   closures per kind {cl}; nucleons (two kinds) {[2 * c for c in cl]}")
    forced = allowed = 0; miss = []
    for sym, Z, N in NUC:
        pr, why = predict(order, Z, N); m = meas[(Z, N)][0]
        f = pr == [m]; a = m in pr
        forced += f; allowed += a
        if not a: miss.append(f"{sym}-{Z + N}")
        print(f"   {sym}-{Z + N:<3d} measured {m:5s} filled {'/'.join(pr):18s} {'HIT' if f else ('allowed, not forced' if a else 'MISS')}   ({why})")
    print(f"   score: forced {forced} of 12; measured among the allowed {allowed} of 12; misses: {', '.join(miss) or 'none'}")
