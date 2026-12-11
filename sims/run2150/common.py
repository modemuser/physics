"""run2150: shared tables (exact integers), the full hop (run 2142 arm A / run 2147), progress and dashboard writer."""
import sys, os, json, time, math
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(os.path.dirname(HERE)))
import numpy as np
from physics import e8, tick, spacetime, labels

T0 = time.time()
R = np.array(e8.ROOTS, dtype=np.int64)
C8 = np.array(e8.CARTAN, dtype=np.int64)
PR = R @ C8 @ R.T
INDEX = e8.INDEX
TH = np.array(e8.THETA, dtype=np.int64)
THROW = TH @ C8
LOOP = np.array(e8.word((4, 2, 3, 5, 1, 6, 7, 8)), dtype=np.int64)
WT = np.array(tick.tick_matrix(), dtype=np.int64)
U2 = np.array((1, 2, 2, 3, 2, 2, 1, 1), dtype=np.int64)
LAYOUTS = np.load(os.path.join(os.path.dirname(HERE), 'run2139', 'hop_paths.npz'))['layouts']   # (3, 4, 2)
LAYNAMES = ['i', 'ii', 'iii']
SPACE2 = np.array([[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]], dtype=object)            # twice the space parts
O = lambda M: np.array(M, dtype=object)
I12 = np.eye(12, dtype=object)


def Tmat(j):
    M = np.zeros((12, 12), dtype=object)
    M[:8, :8] = LOOP
    M[8:, 8:] = np.eye(4, dtype=np.int64)
    row = np.zeros(12, dtype=object)
    row[:8] = -(THROW @ LOOP)
    for k in range(4):
        if k != j:
            row[8 + k] = 1
    H = np.zeros((12, 12), dtype=object)
    H[:8, :] = np.outer(TH, row)
    H[8 + j, :] = row
    return M + H


TJ = [Tmat(j) for j in range(4)]
P = np.zeros((12, 12), dtype=object)
P[:8, :8] = np.eye(8, dtype=np.int64)
for k in range(4):
    P[8 + (k + 1) % 4, 8 + k] = 1
W12 = P.T @ TJ[0]
G = np.zeros((12, 12), dtype=object)
G[:8, :8] = C8
G[8:, 8:] = np.eye(4, dtype=np.int64) - np.ones((4, 4), dtype=np.int64)
GM = G[8:, 8:]
NT = 240
MT = [I12]; WP = [I12]
for t in range(NT):
    MT.append(TJ[t % 4] @ MT[-1]); WP.append(W12 @ WP[-1])


def qM(x):
    x = O(list(x)); return int(x @ GM @ x)


def n8(a):
    a = O(list(a)); return int(a @ O(C8) @ a)


def n12(s):
    s = O(list(s)); return int(s @ G @ s)


def Tx(x):
    return int(sum(int(c) for c in x))


def space2(x):
    return [int(c) for c in O(list(x)) @ SPACE2]


def plate(x):
    return {LAYNAMES[k]: [int(c) for c in O(list(x)) @ O(LAYOUTS[k])] for k in range(3)}


PROG = {'started': time.strftime('%H:%M:%S'), 'stages': [], 'done': False}


def progress(stage, info):
    PROG['stages'].append({'stage': stage, 'secs': round(time.time() - T0, 1), 'info': info})
    json.dump(PROG, open(os.path.join(HERE, 'progress.json'), 'w'), indent=1)
    print(f"[{time.time() - T0:6.1f}s] {stage}: {info}", flush=True)


def J(o):
    return json.loads(json.dumps(o, default=lambda v: int(v) if isinstance(v, (np.integer,)) else (float(v) if isinstance(v, np.floating) else str(v))))
