import os, sys
sys.path.insert(0, '<local-path>'); sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from fractions import Fraction as Fr
from physics import e8, tick
import parta

def components(root):
    """g_t = f/30 + sum_j A_j cos(w_j t + c_j); returns f, list of (name, A, w, c), exact bits."""
    g = tick.bits(root)
    f, c1, a2, p3, p5, ok = parta.decompose(g)
    assert ok
    x0, x1, x2 = [float(v) for v in p3]
    a3 = np.hypot(x0, (x1 - x2) / np.sqrt(3)); c3 = np.arctan2(-(x1 - x2) / np.sqrt(3), x0)
    comps = [('2', float(a2), np.pi, 0.0), ('3', a3, 2 * np.pi / 3, c3)]
    for k in (1, 2):
        z = sum(float(p5[t]) * np.exp(-2j * np.pi * k * t / 5) for t in range(5)) * 2 / 5
        comps.append(('5.%d' % k, abs(z), 2 * np.pi * k / 5, float(np.angle(z))))
    return f, comps, g

def level_path(root, T):
    g = tick.bits(root)
    n = [0]
    for t in range(T):
        n.append(n[-1] - g[t % 30])
    return n          # n[t] = level_after(root, t)

def ripple_params(f, comps):
    """n(t) = -(f/30) t + nbar + sum_j B_j cos(w_j t + psi_j);  B_j = A_j/(2 sin(w_j/2)), psi_j = c_j - w_j/2 + pi/2"""
    out = []
    for name, A, w, c in comps:
        B = A / (2 * np.sin(w / 2))
        out.append((name, B, w, c - w / 2 + np.pi / 2, A, c))
    nbar = sum(A / (2 * np.sin(w / 2)) * np.sin(c - w / 2) for name, A, w, c in comps)
    return nbar, out

def reps():
    """one root per type (class of counts, |f|, f>=0 first)"""
    seen, out = set(), []
    for r in e8.ROOTS:
        E, Q = tick.counts(r); f = tick.day_sum(r)
        key = (E, Q, abs(f))
        if key in seen or f < 0: continue
        seen.add(key); out.append((key, r))
    return out
