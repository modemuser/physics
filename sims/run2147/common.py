"""run2142: shared tables (exact integers) and the progress/dashboard writer."""
import sys, os, json, time
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(os.path.dirname(HERE)))
import numpy as np
from physics import e8, tick, spacetime

T0 = time.time()
R = np.array(e8.ROOTS, dtype=np.int64)
C8 = np.array(e8.CARTAN, dtype=np.int64)
PR = R @ C8 @ R.T                                   # <a, b>
INDEX = e8.INDEX
TH = np.array(e8.THETA, dtype=np.int64)
THROW = TH @ C8                                      # <., theta>
LOOP = np.array(e8.word((4, 2, 3, 5, 1, 6, 7, 8)), dtype=np.int64)   # the eight reflections (c8)
WT = np.array(tick.tick_matrix(), dtype=np.int64)    # the tick W (nine reflections) = s_theta LOOP
WPERM = np.array([INDEX[tuple(int(v) for v in WT @ R[i])] for i in range(240)])
NEG = np.array([INDEX[tuple(-v for v in r)] for r in e8.ROOTS])
LINE = np.minimum(np.arange(240), NEG)               # a chronon = a root with its opposite
U2 = np.array((1, 2, 2, 3, 2, 2, 1, 1), dtype=np.int64)
U2P = R @ C8 @ U2                                    # <a, u2>
G0 = R @ THROW                                       # <a, theta>
G1 = G0[WPERM]                                       # <W a, theta>
# REFL[b, a] = index of s_b(a) = a - <a,b> b
REFL = np.zeros((240, 240), dtype=np.int64)
for b in range(240):
    for a in range(240):
        REFL[b, a] = INDEX[tuple(int(v) for v in R[a] - PR[a, b] * R[b])]
LAYOUTS = np.load(os.path.join(os.path.dirname(HERE), 'run2139', 'hop_paths.npz'))['layouts']   # (3, 4, 2)
LAYNAMES = ['i', 'ii', 'iii']
C12 = np.array(spacetime.cartan(12), dtype=np.int64)
LINKS = np.array(spacetime.null_links(12), dtype=np.int64)


def progress(arm, stage, info):
    f = os.path.join(HERE, 'progress.json')
    try:
        P = json.load(open(f))
    except Exception:
        P = {'stages': []}
    P['stages'].append({'arm': arm, 'stage': stage, 'secs': round(time.time() - T0, 1), 'info': info,
                        'at': time.strftime('%H:%M:%S')})
    json.dump(P, open(f, 'w'), indent=1)
    print(f"[{time.time() - T0:6.1f}s] {arm} {stage}: {info}", flush=True)


def save(arm, res):
    f = os.path.join(HERE, 'results.json')
    try:
        allr = json.load(open(f))
    except Exception:
        allr = {}
    allr[arm] = res
    json.dump(allr, open(f, 'w'), indent=1, default=str)
