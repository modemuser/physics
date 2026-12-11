# SEPARATED number search (not a test). Pool: run 1705's exact numbers.
import itertools, random
from fractions import Fraction as F
gaps = [F(-1,5), F(4,21), F(-1,26), F(6,73), F(72,1711)]
sc = [F(8,15), F(11,21), F(1,6), F(83,219), F(1229,5133)]
sh = [F(5,6), F(5,21), F(35,156), F(56,219), F(905,5133)]
pool = gaps + sc + sh
cands = {}
def add(v, name):
    cands.setdefault(v, name)
for i, x in enumerate(pool):
    add(x, "v%d" % i)
for (i, x), (j, y) in itertools.combinations(list(enumerate(pool)), 2):
    add(x + y, "v%d+v%d" % (i, j)); add(x * y, "v%d*v%d" % (i, j)); add(x - y, "v%d-v%d" % (i, j)); add(y - x, "v%d-v%d" % (j, i))
    if y != 0: add(x / y, "v%d/v%d" % (i, j))
    if x != 0: add(y / x, "v%d/v%d" % (j, i))
vals = [(float(v), n, v) for v, n in cands.items()]
print("pool size", len(pool), "distinct candidates", len(vals))
tol = 1e-3
for tn, t in (("2/9", 2/9), ("0.222222047 (fitted guide)", 0.222222047), ("1/3", 1/3), ("2/3", 2/3)):
    hits = [(n, str(v)) for f, n, v in vals if abs(f - t) < tol]
    exact = [(n, str(v)) for f, n, v in vals if abs(f - t) < 1e-12]
    print(tn, "hits within", tol, ":", len(hits), hits[:6], " exact:", exact)
random.seed(1)
tot = 0; M = 400
for _ in range(M):
    t = random.uniform(0.1, 0.9)
    tot += sum(1 for f, n, v in vals if abs(f - t) < tol)
print("mean chance hits per random target at tol", tol, ":", tot / M)
