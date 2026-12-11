"""run2152: shared tables (exact integers), conventions of run 2151. Both inputs: theta and the root two chronons make;
only where two chronons share a pixel, in the root they make."""
import sys, os, json, time
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(os.path.dirname(HERE)))
import numpy as np
from physics import e8, tick

T0 = time.time()
R = np.array(e8.ROOTS, dtype=np.int64)
C8 = np.array(e8.CARTAN, dtype=np.int64)
PR = (R @ C8 @ R.T).astype(np.int64)                 # <a, b>
INDEX = e8.INDEX
TH = np.array(e8.THETA, dtype=np.int64)
THI = INDEX[tuple(e8.THETA)]
CM = np.array(e8.word((4, 2, 3, 5, 1, 6, 7, 8)), dtype=np.int64)     # c: the eight reflections (as run 2142's LOOP)
WT = np.array(tick.tick_matrix(), dtype=np.int64)                    # W = s_theta c
idx = lambda v: INDEX[tuple(int(t) for t in v)]
CPERM = np.array([idx(CM @ R[i]) for i in range(240)])
WPERM = np.array([idx(WT @ R[i]) for i in range(240)])
NEG = np.array([idx(-R[i]) for i in range(240)])
U2 = np.array((1, 2, 2, 3, 2, 2, 1, 1), dtype=np.int64)
SIGMA = (R @ C8 @ U2).astype(np.int64)
DAYSUM = np.array([tick.day_sum(r) for r in e8.ROOTS])
COUNTS = np.array([tick.counts(r) for r in e8.ROOTS])              # (E, Q), read with W and theta
LAYOUTS = np.load(os.path.join(os.path.dirname(HERE), 'run2139', 'hop_paths.npz'))['layouts'][:2].astype(np.int64)  # (i), (ii)
SPACE2 = np.array([[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]], dtype=np.int64)   # twice the space part of each link
# s_theta c = W (run 2145), and c^15 = -1
sth = np.eye(8, dtype=np.int64) - np.outer(TH, TH @ C8)
assert (sth @ CM == WT).all()
assert (np.linalg.matrix_power(CM, 15) == -np.eye(8, dtype=np.int64)).all()
# pure-tone roots: period 3 (counts (10,20)), period 5 (counts (18,12)), +-u2 (counts (0,30))
BITS = np.array([tick.bits(r) for r in e8.ROOTS])
P3 = [i for i in range(240) if (BITS[i] == np.roll(BITS[i], 3)).all()]
P5 = [i for i in range(240) if (BITS[i] == np.roll(BITS[i], 5)).all() and DAYSUM[i] == 0]
PU = [i for i in range(240) if abs(SIGMA[i]) == 2]
assert len(P3) == 6 and len(P5) == 20 and len(PU) == 2, (len(P3), len(P5), len(PU))


def qM(x):
    x = np.asarray(x, dtype=np.int64)
    return (x * x).sum(-1) - x.sum(-1) ** 2


def save(key, res):
    f = os.path.join(HERE, 'results.json')
    try:
        allr = json.load(open(f))
    except Exception:
        allr = {}
    allr[key] = res
    json.dump(allr, open(f, 'w'), indent=1, default=str)


def log(msg):
    print(f"[{time.time() - T0:6.1f}s] {msg}", flush=True)
