"""Run 1003: the wave rule as the reading of a scattering walk.

State at whole ticks: link amplitudes b(x, e), one for each cell x and each of the eight corners
e in {0,1}^3 (the link joins cell x and the corner site x - e), and one stub amplitude h(x) per cell.

  reading     a(x) = (1 - k(x)) * mean_e b(x, e) + k(x) * h(x)
  cell        b+(x, e) = 2 a(x) - b(x, e);   h'(x) = h(x) - 2 a(x)   (the stub returns reversed)
  corner      beta(y) = mean_e b+(y + e, e);  b'(x, e) = 2 beta(x - e) - b+(x, e)

Checks, on a periodic box with random k and random initial amplitudes:
  1. the reading obeys the wave rule of paper II at c^2 = 4,
       a(t+1) = 2 a(t) - a(t-1) + 4 [(1 - k) avg a(t) - a(t)];
  2. N = sum_x [ mean_e b(x, e)^2 + k/(1 - k) h(x)^2 ] is conserved;
  3. a(x)^2 <= (1 - k(x)) N at every tick.
"""
import itertools
import numpy as np

CORNERS = list(itertools.product((0, 1), repeat=3))


def avg_lazy(f):
    out = np.zeros_like(f)
    for d in itertools.product((-1, 0, 1), repeat=3):
        w = np.prod([0.5 if c == 0 else 0.25 for c in d])
        out += w * np.roll(f, [-c for c in d], axis=(0, 1, 2))   # f(x + d)
    return out


def reading(b, h, k):
    return (1 - k) * b.mean(axis=0) + k * h


def norm(b, h, k):
    return ((b ** 2).mean(axis=0) + k / (1 - k) * h ** 2).sum()


def tick(b, h, k):
    a = reading(b, h, k)
    bp = 2 * a[None] - b
    h2 = h - 2 * a
    # beta(y) = mean_e bp(y + e, e)
    beta = np.mean([np.roll(bp[i], [-c for c in e], axis=(0, 1, 2)) for i, e in enumerate(CORNERS)], axis=0)
    # b'(x, e) = 2 beta(x - e) - bp(x, e)
    b2 = np.stack([2 * np.roll(beta, list(e), axis=(0, 1, 2)) - bp[i] for i, e in enumerate(CORNERS)])
    return b2, h2


def run(n=12, ticks=400, kmax=0.95, seed=0):
    rng = np.random.default_rng(seed)
    k = np.where(rng.random((n, n, n)) < 0.3, kmax * rng.random((n, n, n)), 0.0)
    b = rng.normal(size=(8, n, n, n))
    h = rng.normal(size=(n, n, n))
    N0 = norm(b, h, k)
    hist = [reading(b, h, k)]
    worst_wave = worst_norm = worst_bound = 0.0
    for t in range(ticks):
        b, h = tick(b, h, k)
        a = reading(b, h, k)
        hist.append(a)
        worst_norm = max(worst_norm, abs(norm(b, h, k) / N0 - 1))
        worst_bound = max(worst_bound, (a ** 2 / ((1 - k) * N0)).max())
        if len(hist) >= 3:
            a2, a1, a0 = hist[-1], hist[-2], hist[-3]
            rule = 2 * a1 - a0 + 4 * ((1 - k) * avg_lazy(a1) - a1)
            worst_wave = max(worst_wave, np.abs(a2 - rule).max())
    return worst_wave, worst_norm, worst_bound, np.abs(hist[-1]).max(), np.abs(hist[0]).max()


if __name__ == "__main__":
    for seed, kmax in [(0, 0.5), (1, 0.95), (2, 0.0)]:
        ww, wn, wb, last, first = run(seed=seed, kmax=kmax)
        print(f"kmax={kmax:4.2f}  wave-rule residual {ww:.2e}  norm drift {wn:.2e}  "
              f"max a^2/((1-k)N) {wb:.3e}  max|a| first {first:.3f} last {last:.3f}")
