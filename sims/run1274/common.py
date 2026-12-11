"""Shared: the exact engine of run 1269 (imported, unchanged) and the box's states for all chords."""
import os, sys, json, itertools, numpy as np
from collections import Counter, defaultdict
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), 'run1269'))
sys.path.insert(0, os.path.dirname(os.path.dirname(HERE)))
import run as R          # run 1269's run.py (exact Wave, make_box, render)
n = 8
LJ = int(round(R.NZ * float(R.EIGHTH_TURN)))   # 3
def box(latch=True):
    return R.make_box(8, 'Hall', LJ if latch else 0, 'every', 'layer_first')
def all_states(latch=True, rounds=3):
    b = box(latch)
    S = np.zeros((256, 256), complex)
    keys = []
    for c in range(256):
        w = R.render(8, c, rounds, b)
        S[c] = w.floats()
        keys.append(R.prob_key(w))
    return S, keys
