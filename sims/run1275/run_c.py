"""Run 1275 part C: the stream part B found on the left, read exactly (pattern, lead-in, share) at single places."""
import json, importlib.util, numpy as np
from fractions import Fraction
spec = importlib.util.spec_from_file_location("r", "<local-path>")
r = importlib.util.module_from_spec(spec); spec.loader.exec_module(r)
T = 8192; out = {}
def lead_and_period(s, maxP=400):
    # smallest P, then the earliest tick from which s repeats with P to the end
    n = len(s)
    for P in range(1, maxP):
        if (s[n - 2048 + P:] == s[n - 2048:-P]).all():
            k = n - 2048
            while k > 0 and s[k - 1] == s[k - 1 + P]: k -= 1
            return P, k
    return None, None
for w in [1, 2, 3, 4, 5, 6, 8, 16]:
    L = w + 2 * T + 64; a = T + 32
    kinds = np.zeros(L, dtype=np.uint8); kinds[a:a + w] = 1
    x0 = np.ones((L, 3), dtype=np.uint8); x0[a:a + w] = 0
    W, _ = r.run_line(L, kinds, x0, T)
    row = {}
    for d in [-1, -2, -3, -10, -100, -1000]:
        i = a + d; s = W[:, i]
        P, k = lead_and_period(s)
        if P:
            pat = s[k:k + P].tolist()
            row[str(d)] = {"period": P, "repeats_from_tick": int(k), "pattern": "".join(map(str, pat)), "share": str(Fraction(sum(pat), P))}
        else:
            row[str(d)] = {"period": None, "ones_last2048": int(s[-2048:].sum())}
    i = a; s = W[:, i]; P, k = lead_and_period(s)
    row["inside0"] = {"period": P, "repeats_from_tick": k, "pattern": "".join(map(str, s[k:k + P].tolist())) if P else None}
    row["right_side_all_bits_every_tick"] = bool((W[:, a + w:] == 1).all())
    out[f"w={w}"] = row
    print(w, row, flush=True)
json.dump(out, open("<local-path>", "w"), indent=1)
