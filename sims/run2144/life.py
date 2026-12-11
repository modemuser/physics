"""run2144: E8's own addition as a Life rule. Exact integers throughout.

A plate is an array (..., L, L, 8) of int16: each pixel the zero vector (empty) or an E8 root in simple-root
coordinates (src/python/physics/e8.py). One tick: s_x = sum of the neighbours' vectors; new state s_x if <s_x, s_x> = 2, else 0.
"""
import json, os, sys, time
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(os.path.dirname(HERE)))
from physics.e8 import ROOTS, ROOT_ARRAY, CARTAN, EDGES  # noqa: E402
from physics.tick import tick_matrix  # noqa: E402

C16 = CARTAN.astype(np.int16)
R16 = ROOT_ARRAY.astype(np.int16)                      # (240, 8)
GRAM = (ROOT_ARRAY @ CARTAN @ ROOT_ARRAY.T).astype(np.int64)   # (240, 240) products
W = tick_matrix().astype(np.int16)

N4 = [(1, 0), (-1, 0), (0, 1), (0, -1)]
DIAG = [(1, 1), (1, -1), (-1, 1), (-1, -1)]
NBH = {"N4": N4, "N4+": N4 + [(0, 0)], "N8": N4 + DIAG, "N8+": N4 + DIAG + [(0, 0)]}

_POW = (13 ** np.arange(8)).astype(np.int64)
_KEYS = ((ROOT_ARRAY + 6) * _POW).sum(1)
_ORDER = np.argsort(_KEYS)
_SK = _KEYS[_ORDER]


def norm(S):
    """<s, s> = 2 sum v_i^2 - 2 sum over the diagram's edges v_i v_j (int32)."""
    v = S.astype(np.int32)
    n = (v * v).sum(-1)
    for a, b in EDGES:
        n -= v[..., a - 1] * v[..., b - 1]
    return 2 * n


def step(S, nb):
    """One synchronous tick. S: (..., L, L, 8) int16."""
    s = np.zeros_like(S)
    for dx, dy in NBH[nb]:
        s += S if (dx, dy) == (0, 0) else np.roll(S, (dx, dy), axis=(-3, -2))
    keep = norm(s) == 2
    return s * keep[..., None].astype(np.int16)


def occ(S):
    return np.any(S != 0, axis=-1)


def index(S):
    """Root index + 1 at occupied pixels, 0 at empty ones (uint8)."""
    o = occ(S)
    k = ((S.astype(np.int64) + 6) * _POW).sum(-1)
    pos = np.clip(np.searchsorted(_SK, k), 0, 239)
    idx = _ORDER[pos] + 1
    assert (~o | (_SK[pos] == k)).all(), "a non-root on the plate"
    return np.where(o, idx, 0).astype(np.uint8)


def plate(L):
    return np.zeros((L, L, 8), dtype=np.int16)


def soup(L, density, rng):
    S = plate(L)
    m = rng.random((L, L)) < density
    S[m] = R16[rng.integers(0, 240, size=int(m.sum()))]
    return S


def show(S):
    """Roots written out: list of (x, y, root)."""
    xs, ys = np.nonzero(occ(S))
    return [[int(x), int(y), [int(v) for v in S[x, y]]] for x, y in zip(xs, ys)]


class Progress:
    def __init__(self):
        self.p = os.path.join(HERE, "progress.json")
        self.d = json.load(open(self.p)) if os.path.exists(self.p) else {}

    def put(self, key, val):
        self.d[key] = val
        self.d["updated"] = time.strftime("%H:%M:%S")
        json.dump(self.d, open(self.p, "w"))
        open(os.path.join(HERE, "progress.js"), "w").write("window.PROGRESS = " + json.dumps(self.d) + ";")


def save_result(key, val):
    p = os.path.join(HERE, "results.json")
    d = json.load(open(p)) if os.path.exists(p) else {}
    d[key] = val
    json.dump(d, open(p, "w"), indent=1)
