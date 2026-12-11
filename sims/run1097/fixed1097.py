"""Run 1097 part 1, third look: probe with a fixed momentum instead of one that shrinks with the period."""
import math, numpy as np
exec(open("mean1097.py").read().split("for scale in")[0])
for Ts, h in (((16, 8, 4), 0.02), ((64, 32, 16), 0.02), ((128, 64, 32), 0.02), ((256, 128, 64), 0.01), ((64, 32, 16), 0.04), ((64, 32, 16), 0.01), ((64, 32, 16), 0.003)):
    L = max(Ts); bs = [sum(cs(Ts[k], t) * d[k] for k in range(3)) for t in range(L)]; g = table(bs, h=h)
    print("periods %-14s momentum %.3f (phase per period %.2f): off the time-mean of the tables %.1e; of the rates %.1e; parts 4e-02" % (Ts, h, h * L * 0.97, np.abs(g - want(bs)).max(), np.abs(g - rate_table(bs)).max()))
