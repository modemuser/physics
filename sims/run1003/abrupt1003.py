"""Run 1003, second check: matter switched on abruptly at c^2 = 4, in a periodic box.

Three-term rule (paper II, eq. 2), started from a uniform field a(0) = a(1) = 1/2: run 983 found
linear growth of the alternating modes. The scattering walk, started from the uniform state
b = 1/2 with empty stubs, has an orthogonal step, so its reading cannot grow.
"""
import numpy as np
from scatter1003 import avg_lazy, reading, tick, norm


def blob(n, K=0.5, width=1.0):
    g = np.arange(n) - n // 2
    X, Y, Z = np.meshgrid(g, g, g, indexing="ij")
    return K * np.exp(-(X ** 2 + Y ** 2 + Z ** 2) / (2 * width ** 2))


def three_term(k, ticks, marks):
    a0 = np.full(k.shape, 0.5)
    a1 = a0.copy()
    out, top = {}, 0.0
    for t in range(2, ticks + 1):
        a0, a1 = a1, 2 * a1 - a0 + 4 * ((1 - k) * avg_lazy(a1) - a1)
        top = max(top, np.abs(a1).max())
        if t in marks:
            out[t] = top
    return out


def walk(k, ticks, marks):
    b = np.full((8,) + k.shape, 0.5)
    h = np.zeros(k.shape)
    N0 = norm(b, h, k)
    out, top = {}, 0.0
    for t in range(1, ticks + 1):
        b, h = tick(b, h, k)
        top = max(top, np.abs(reading(b, h, k)).max())
        if t in marks:
            out[t] = (top, norm(b, h, k) / N0 - 1)
    return out


if __name__ == "__main__":
    n, ticks = 16, 4000
    marks = (100, 1000, 2000, 4000)
    for name, k in [("one cell k=0.5", np.where(blob(n, 1, 0.01) > 0.5, 0.5, 0.0)),
                    ("blob K=0.5 width 1", blob(n))]:
        tt = three_term(k, ticks, marks)
        ww = walk(k, ticks, marks)
        print(name)
        for t in marks:
            print(f"  t={t:5d}  three-term max|a| so far {tt[t]:10.3f}   walk max|a| so far {ww[t][0]:7.3f}  norm drift {ww[t][1]:.1e}")
