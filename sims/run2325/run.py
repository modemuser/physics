"""Run 2325: the recoil from a coupled two-body walk."""
from physics.matter import twobody as T

for L, ratio, alpha in ((6, 3.0, 1.0), (6, 1.0, 2.0), (8, 3.0, 1.0), (6, 1836.15, 1.0)):
    lv = T.levels(L, 1.0, ratio, alpha)
    print(L, ratio, alpha, {k: round(v, 11) for k, v in lv.items()}, "diff", abs(lv["two_body"] - lv["relative_mu"]))
