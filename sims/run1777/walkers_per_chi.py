"""Run 1777: N walkers per chi (per root pair). N = 1 is the pair rule (CRY-832), N = 2 the
'double' reading. Fermion coefficient N/3, scalar N/6 on T_all; vectors unchanged. Gauge loops
on. 4 thresholds, positivity on the path, M_4 >= 1 TeV, masses >= 100 GeV. Lambda from
10^4 to Lambda0 in steps of 0.02 decades. (The put-in Higgs doublet is scaled by N too: a
shift of at most N/10 in b_1; noted as a slip-sized effect.)"""
import runpy, io, contextlib
from fractions import Fraction as F
from itertools import product
import numpy as np
buf = io.StringIO()
with contextlib.redirect_stdout(buf):
    w = runpy.run_path("<local-path>")
COEF = w["COEF"]
for N in range(1, 7):
    COEF["double"]["F"] = F(N, 3); COEF["double"]["S"] = F(N, 6)
    res = {}
    for sLQ, s5, s106 in product("VFS", "VFS", "FS"):
        r = w["window"]("double", "gauge", sLQ, s5, s106, w["lgrid"], K=2001, P=300)
        if r:
            res[f"LQ={sLQ}|slab5={s5}|(10,6)={s106}"] = (r[0]["log10_Lambda"], r[-1]["log10_Lambda"],
                                                        min(x["M4"][0] for x in r), max(x["M4"][1] for x in r))
    # b at the top with all F
    b3 = -11 + F(N, 3) * 27
    print(f"N={N}: b_3(all non-carrier roots Weyl) = {b3}; variants with a solution: {len(res)} of 18")
    for k, v in res.items():
        print(f"     {k:30s} log10 Lambda in [{v[0]}, {v[1]}], log10 M4 in [{v[2]}, {v[3]}]")
