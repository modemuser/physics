"""Run 1060: what a body writes, summed over blocks (see lab_notes.md)."""
import os, json, itertools
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); R41 = os.path.join(HERE, "..", "run1041")
base = open(os.path.join(R41, "lattice1041.py")).read().split("rng = np.random.default_rng(41)")[0]
diag = open(os.path.join(R41, "diag1041.py")).read().split("OUT = {}")[0].split("exec(src)")[1]
exec(base.replace("N = 32; m = 0.3", "N = 64; m = 0.3")); exec(diag)
RES = {}

def block_sum(a, B, off):
    a = np.roll(a, shift=(-off[0], -off[1], -off[2]), axis=(0, 1, 2))
    n = a.shape[0] // B
    return a.reshape(n, B, n, B, n, B).sum(axis=(1, 3, 5))

for U0 in (1e-3, 1e-5):
    for w in (4.0, 8.0):
        phi, wts, _ = packet(U0, w); p = parts(phi, np.full((N, N, N), U0)); tot = sum(p); T = tot.sum()
        for B in (1, 2, 4, 8, 16):
            offs = list(itertools.product(range(B), repeat=3)) if B <= 4 else [tuple(o) for o in np.random.default_rng(B).integers(0, B, size=(8, 3))]
            negs = []
            for off in offs:
                b = block_sum(tot, B, off); negs.append(float(-b[b < 0].sum() / T))
            RES[f"{U0}_{w}_{B}"] = (float(np.mean(negs)), float(np.max(negs)))
            print("field %g, width %g, block %2d: negative share mean %.3e, worst offset %.3e" % (U0, w, B, np.mean(negs), np.max(negs)), flush=True)
json.dump(RES, open(os.path.join(HERE, "res_blocks.json"), "w"), indent=1)
