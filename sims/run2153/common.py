"""run2153: shared tables, exact integers, built from physics/ only (not from the holodeck engine)."""
import sys, os, json, time, itertools, collections
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(os.path.dirname(HERE)))
import numpy as np
from physics import e8, tick

T0 = time.time()
R = np.array(e8.ROOTS, dtype=np.int64)
C8 = np.array(e8.CARTAN, dtype=np.int64)
PR = (R @ C8 @ R.T).astype(np.int64)
INDEX = e8.INDEX
TH = np.array(e8.THETA, dtype=np.int64)
WT = np.array(tick.tick_matrix(), dtype=np.int64)
LOOP = np.array(e8.word((4, 2, 3, 5, 1, 6, 7, 8)), dtype=np.int64)
idx = lambda v: INDEX[tuple(int(t) for t in v)]
WPERM = np.array([idx(WT @ R[i]) for i in range(240)])
NEG = np.array([idx(-R[i]) for i in range(240)])
U2 = np.array((1, 2, 2, 3, 2, 2, 1, 1), dtype=np.int64)
SIGMA = (R @ C8 @ U2).astype(np.int64)
DAYSUM = np.array([tick.day_sum(r) for r in e8.ROOTS])
COUNTS = [tuple(int(v) for v in tick.counts(r)) for r in e8.ROOTS]
BITS = np.array([tick.bits(r) for r in e8.ROOTS])
BDAY = np.array(tick.day_vector(), dtype=np.int64)
sth = np.eye(8, dtype=np.int64) - np.outer(TH, TH @ C8)
assert (sth @ LOOP == WT).all()


def orbit(r):
    o = [r]
    while WPERM[o[-1]] != r:
        o.append(int(WPERM[o[-1]]))
    return o


def bitperiod(i):
    for p in (1, 2, 3, 5, 6, 10, 15, 30):
        if (BITS[i] == np.roll(BITS[i], p)).all():
            return p


RING = np.array([len(orbit(i)) for i in range(240)])
BPER = np.array([bitperiod(i) for i in range(240)])
P3 = [i for i in range(240) if BPER[i] == 3]
P5 = [i for i in range(240) if BPER[i] == 5 and DAYSUM[i] == 0]
PU = [i for i in range(240) if abs(SIGMA[i]) == 2]
# run 2139: A, B = sums of bits over odd and even ticks; D_60 = A (n1 + n3) + B (n2 + n4)
A_ODD = BITS[:, 1::2].sum(1); B_EVEN = BITS[:, 0::2].sum(1)
NODRIFT = [i for i in range(240) if A_ODD[i] == 0 and B_EVEN[i] == 0]


def sub(a, b):
    return idx(R[a] - R[b])


def save(key, res):
    f = os.path.join(HERE, 'results.json')
    try:
        allr = json.load(open(f))
    except Exception:
        allr = {}
    allr[key] = res
    json.dump(allr, open(f, 'w'), indent=1, default=lambda v: int(v) if isinstance(v, np.integer) else str(v))


def log(*msg):
    print(f"[{time.time() - T0:6.1f}s]", *msg, flush=True)


def cnt(it):
    return {str(k): v for k, v in sorted(collections.Counter(it).items(), key=lambda kv: str(kv[0]))}
