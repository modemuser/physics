import sys, itertools, json
sys.path.insert(0, "<local-path>")
from lib import *
COLS = ["first colour", "second colour", "third colour"]
def Rq(k, mem, col):
    for i, r in enumerate(ROWS):
        if r["ck"] == "sixteen" and r["mem"] == mem and tuple(r["cp"]) == LAB[k] and r["col"] == col: return i
QR = {(k, f, c): Rq(k, f, COLS[c]) for k in range(4) for f in "ud" for c in range(3)}
def nuc(flav, copies):
    return [tuple(QR[(ks[c], fl[c], c)] for c in range(3)) for fl in set(itertools.permutations(flav)) for ks in itertools.product(copies, repeat=3)]
P = nuc("uud", range(4)); N = nuc("udd", range(4))
cnt = {"sq8_total": 0, "twice_a_root": 0, "sq8_with_each_triple_a_root_sum": 0}
for p in P:
    for n in N:
        rs = p + n
        if len(set(rs)) < 6: continue
        S = add(*[R[i] for i in rs])
        if sq(S) == 8:
            cnt["sq8_total"] += 1
            h = tuple(a // 2 for a in S)
            if all(a % 2 == 0 for a in S) and h in RS: cnt["twice_a_root"] += 1
            if sq(add(*[R[i] for i in p])) == 2 and sq(add(*[R[i] for i in n])) == 2: cnt["sq8_with_each_triple_a_root_sum"] += 1
print(cnt)
json.dump(cnt, open("<local-path>", "w"))
