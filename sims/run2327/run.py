"""Run 2327: why the observer reads the walk at a quarter turn."""
import math
import numpy as np
import scipy.linalg as sla
from physics.particles import feynman
from physics.quantum import thread as T
from physics.tests.quantum.test_thread import _net

net = _net()
print("angles keeping the total (units of pi):", [round(a / math.pi, 4) for a in T.angles_that_keep_the_total(net)])
psi = np.random.default_rng(3).normal(size=net.coords.shape[0]).astype(np.complex128)
print("rate of the total at 0, pi/2, pi:", [round(T.total_rate(net, t, psi), 4) for t in (0, math.pi / 2, math.pi)])
s, h = np.asarray(feynman.tick(), dtype=float), T.tick_generator()
print("tick = exp(-iH):", np.abs(sla.expm(-1j * h) - s).max(), " inverse = exp(+iH):", np.abs(sla.expm(1j * h) - s.T).max())
k = np.linalg.eigvalsh(h) / (2 * math.pi / 30)
print("eigenvalues of H in units of 2pi/30, off integers by", np.abs(k - np.round(k)).max())
