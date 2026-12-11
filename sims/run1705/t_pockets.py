import sys, time, pickle
sys.path.insert(0, "<local-path>")
from lib import *
t0 = time.time()
out = {}
for N, h in RUNGS:
    P = pocket(N, h)
    S = Smatrix(P)
    print(N, h, "dim", P["B"].shape[0], "det", P["Gram"].det(), time.time()-t0, flush=True)
    out[N] = [[str(S[i, j]) for j in range(8)] for i in range(8)]
import json
json.dump(out, open("<local-path>", "w"))
