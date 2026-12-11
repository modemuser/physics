"""Run 1105, M3 again: the wave (3,0,0) in time, into the targets it is turned into most strongly."""
import os, json, math, itertools
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
exec(open(os.path.join(HERE, "two1105.py")).read().split("rng = np.random.default_rng(12)")[0])
n0 = np.array([3, 0, 0]); tab = TAB["both"]; T = 40; om = math.acos(math.cos(2 * math.pi * 3 / N))
cand = [np.array(n) for n in itertools.product(range(-4, 5), repeat=3) if any(n) and tuple(n) != (3, 0, 0)]
mf = np.array([abs(m_form(n0, n2, tab)) for n2 in cand]); top = [cand[i] for i in np.argsort(-mf)[:4]] + [np.array([0, 3, 0]), np.array([-3, 0, 0])]
V0 = wave(n0); V1 = wave(n0) * np.exp(-1j * om); got = {i: [0j, 0j] for i in range(len(top))}
for t in range(1, T):
    V2 = 2 * mean_w(V1, tab[0], tab[1]) - V0; V0, V1 = V1, V2
    for i, n2 in enumerate(top): got[i].append(complex((V1 * np.conj(wave(n2))).mean()))
def one_mode(m, n2):
    kk = 2 * math.pi * np.array(n2) / N; c = math.cos(kk[0]) * math.cos(kk[1]) * math.cos(kk[2]); a = [0j, 0j]
    for t in range(1, T): a.append(2 * c * a[-1] - a[-2] + 2 * m * np.exp(-1j * om * t))
    return np.array(a)
for i, n2 in enumerate(top):
    mF = m_form(n0, n2, tab); mL = m_lat(n0, n2, tab); gl = np.array(got[i]); aF = one_mode(mF, n2); aL = one_mode(mL, n2); big = np.abs(gl).max()
    print("into %-12s strength: formula %.3e, lattice %.3e (apart by %.1f%%); turned part reaches %.2e; against the one-mode sum with the formula's strength %.1f%%, with the lattice's %.1f%%" % (tuple(int(x) for x in n2), abs(mF), abs(mL), 100 * abs(mF - mL) / abs(mL), big, 100 * np.abs(gl - aF).max() / big, 100 * np.abs(gl - aL).max() / big))
