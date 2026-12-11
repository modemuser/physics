"""D2 vs EIH at random states (random masses, separations ~ 1/eps, velocities ~ sqrt(eps), random directions):
max |a_D2 - a_EIH| / (M/r^2) should scale as eps^2 if D2 = EIH at 1PN."""
import numpy as np
from rules import *
rng = np.random.default_rng(2130); K = 2000
for eps in (0.01, 0.005, 0.0025, 0.00125):
    q = rng.uniform(0.05, 1, K); m1 = 1 / (1 + q); m = np.stack([m1, 1 - m1], 1)
    r = rng.uniform(0.5, 2, K) / eps; th = rng.uniform(0, 2 * np.pi, K)
    x = np.zeros((K, 2, 2)); x[:, 1, 0] = r * np.cos(th); x[:, 1, 1] = r * np.sin(th)
    v = rng.normal(size=(K, 2, 2)) * np.sqrt(eps)
    d = np.abs(RULES['D2'](x, v, m) - RULES['EIH'](x, v, m)).max(axis=(1, 2)) * r ** 2
    b = np.abs(RULES['B0'](x, v, m) - RULES['EIH'](x, v, m)).max(axis=(1, 2)) * r ** 2
    s = np.abs(RULES['static'](x, v, m) - RULES['EIH'](x, v, m)).max(axis=(1, 2)) * r ** 2
    print(f"eps={eps:<8} D2: max {d.max():.3e} (/eps^2 {d.max()/eps**2:.1f}; median/eps^2 {np.median(d)/eps**2:.2f}; median/eps {np.median(d)/eps:.4f})   B0: max {b.max():.3e} (/eps {b.max()/eps:.1f})   static(run2123): max {s.max():.3e} (/eps {s.max()/eps:.1f})")
